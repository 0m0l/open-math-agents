import OMAStatements.S_mo_458290

/-!
# An embedded PL disk bounding a null-homotopic PL circle in an open subset of ℝ⁴

Source [MathOverflow 458290](https://mathoverflow.net/questions/458290).
-/

namespace OMA.P_mo_458290

open Set
open scoped Affine
open OMA.S_mo_458290

/-!
## Proof outline

A map is handled through its graph: `PLOn f S` says that the graph of `f` over `S` is a finite union of convex
hulls of finite sets (`IsPoly`). Such sets are stable under half-space cuts, products and affine images, so PL maps are
stable under composition, pairing and maxima, and an injective PL map has a PL inverse on its image.

1. `extend`: a PL function on an embedded PL circle `K` in an open set `U` extends to a Lipschitz PL function on the
   whole space that vanishes off `U`.
2. `shear`, `fill_local`: if `l` is such an extension, `x ↦ x + s * l x • d` is, for small `s`, a PL homeomorphism of
   the space that maps `U` onto `U`. So "bounds an embedded PL disk in `U`" is locally constant along `f + t * β • d`.
3. `fill_move`: hence it is constant for `t ∈ [0, 1]` if all these curves are embedded and lie in `U`.
4. `exists_dir`: they are all embedded for almost every `d`. A double point forces `d` to be a multiple of a difference
   of two points of the curve, and these multiples lie in finitely many subspaces of dimension at most 3. Dimension 4 is
   used here and in step 6.
5. `fill_moves`, `fill_of_homotopy`: with a PL partition of unity, finitely many such moves follow the null-homotopy
   until the curve lies in a small ball in `U`.
6. `fill_cone`: there the cone from a generic point is an embedded PL disk. The cone points to avoid lie in finitely many
   affine subspaces of dimension at most 3.
-/

/-- Compact polyhedra: finite unions of convex hulls of finite sets. -/
inductive IsPoly {E : Type*} [AddCommGroup E] [Module ℝ E] : Set E → Prop
  | empty : IsPoly ∅
  | hull (P : Finset E) : IsPoly (convexHull ℝ (P : Set E))
  | union {S T : Set E} : IsPoly S → IsPoly T → IsPoly (S ∪ T)

section cut
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `g u ≠ g v`, the unique zero of `g` on the line through `u` and `v`. -/
noncomputable def crossPt (g : E →ₗ[ℝ] ℝ) (u v : E) : E := (g u - g v)⁻¹ • (g u • v - g v • u)

lemma crossPt_right (g : E →ₗ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C) {u : E} (hu : 0 ≤ g u) :
    Convex ℝ {v | g v < 0 ∧ crossPt g u v ∈ C} := by
  rintro v ⟨hv, hvC⟩ w ⟨hw, hwC⟩ a b ha hb hab
  have h1 : 0 < g u - g v := by linarith
  have h2 : 0 < g u - g w := by linarith
  have hD : g u - g (a • v + b • w) = a * (g u - g v) + b * (g u - g w) := by
    simp only [map_add, map_smul, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  have hlt : g (a • v + b • w) < 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hw
    · nlinarith [mul_pos ha' (neg_pos.2 hv), mul_nonneg hb (neg_pos.2 hw).le]
  have hDpos : 0 < a * (g u - g v) + b * (g u - g w) := by linarith
  refine ⟨hlt, ?_⟩
  have key := hC hvC hwC (a := a * (g u - g v) / (a * (g u - g v) + b * (g u - g w)))
    (b := b * (g u - g w) / (a * (g u - g v) + b * (g u - g w)))
    (by positivity) (by positivity) (by field_simp)
  convert key using 1
  unfold crossPt
  rw [hD]
  simp only [map_add, map_smul, smul_eq_mul]
  have e1 := h1.ne'
  have e2 := h2.ne'
  have e3 := hDpos.ne'
  have : b = 1 - a := by linarith
  match_scalars <;> field_simp <;> subst this <;> ring

lemma crossPt_left (g : E →ₗ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C) {v : E} (hv : g v < 0) :
    Convex ℝ {u | 0 ≤ g u ∧ crossPt g u v ∈ C} := by
  rintro u ⟨hu, huC⟩ w ⟨hw, hwC⟩ a b ha hb hab
  have h1 : 0 < g u - g v := by linarith
  have h2 : 0 < g w - g v := by linarith
  have hD : g (a • u + b • w) - g v = a * (g u - g v) + b * (g w - g v) := by
    simp only [map_add, map_smul, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  have hge : 0 ≤ g (a • u + b • w) := by
    simp only [map_add, map_smul, smul_eq_mul]; positivity
  have hDpos : 0 < a * (g u - g v) + b * (g w - g v) := by linarith
  refine ⟨hge, ?_⟩
  have key := hC huC hwC (a := a * (g u - g v) / (a * (g u - g v) + b * (g w - g v)))
    (b := b * (g w - g v) / (a * (g u - g v) + b * (g w - g v)))
    (by positivity) (by positivity) (by field_simp)
  convert key using 1
  unfold crossPt
  rw [hD]
  simp only [map_add, map_smul, smul_eq_mul]
  have e1 := h1.ne'
  have e2 := h2.ne'
  have e3 := hDpos.ne'
  have : b = 1 - a := by linarith
  match_scalars <;> field_simp <;> subst this <;> ring

lemma crossPt_mem_segment (g : E →ₗ[ℝ] ℝ) {u v : E} (hu : 0 ≤ g u) (hv : g v < 0) :
    crossPt g u v ∈ segment ℝ u v := by
  have h1 : 0 < g u - g v := by linarith
  refine ⟨- g v / (g u - g v), g u / (g u - g v), div_nonneg (by linarith) h1.le,
    div_nonneg hu h1.le, by field_simp; ring, ?_⟩
  unfold crossPt
  match_scalars <;> field_simp

lemma g_crossPt (g : E →ₗ[ℝ] ℝ) (u v : E) : g (crossPt g u v) = 0 := by
  simp only [crossPt, map_sub, map_smul, smul_eq_mul]; ring

lemma mem_segment_crossPt (g : E →ₗ[ℝ] ℝ) {u v x : E} (hu : 0 ≤ g u) (hv : g v < 0)
    (hx : x ∈ segment ℝ u v) (hgx : 0 ≤ g x) : x ∈ segment ℝ u (crossPt g u v) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  simp only [map_add, map_smul, smul_eq_mul] at hgx
  rcases hu.eq_or_lt with h0 | hpos
  · have : b = 0 := by
      rw [← h0] at hgx
      by_contra hne
      have : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      nlinarith
    subst this
    have : a = 1 := by linarith
    subst this
    simpa using left_mem_segment ℝ u (crossPt g u v)
  · have h1 : 0 < g u - g v := by linarith
    refine ⟨1 - b * (g u - g v) / g u, b * (g u - g v) / g u, ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hpos]
      have : a = 1 - b := by linarith
      subst this; linarith
    · have : a = 1 - b := by linarith
      subst this
      unfold crossPt
      have := h1.ne'
      match_scalars <;> field_simp <;> ring

open Classical in
theorem hull_cut (P : Finset E) (g : E →ₗ[ℝ] ℝ) :
    ∃ Q : Finset E, convexHull ℝ (Q : Set E) = convexHull ℝ (P : Set E) ∩ {x | 0 ≤ g x} := by
  set Pp := P.filter (fun x => 0 ≤ g x) with hPp
  set Pm := P.filter (fun x => g x < 0) with hPm
  have hP : (P : Set E) = (Pp : Set E) ∪ Pm := by
    ext x
    simp only [hPp, hPm, Finset.coe_filter, mem_union, mem_setOf_eq, Finset.mem_coe]
    rcases le_or_gt 0 (g x) with h | h
    · simp [h]
    · simp [h]
  have hHconv : Convex ℝ {x | 0 ≤ g x} := convex_halfSpace_ge g.isLinear 0
  refine ⟨Pp ∪ Finset.image₂ (crossPt g) Pp Pm, ?_⟩
  apply Subset.antisymm
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter hHconv)
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image₂, mem_union, mem_image2, Finset.mem_coe] at hx
    rcases hx with hx | ⟨u, hu, v, hv, rfl⟩
    · rw [hPp, Finset.mem_filter] at hx
      exact ⟨subset_convexHull ℝ _ hx.1, hx.2⟩
    · rw [hPp, Finset.mem_filter] at hu
      rw [hPm, Finset.mem_filter] at hv
      refine ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu.1)
        (subset_convexHull ℝ _ hv.1) (crossPt_mem_segment g hu.2 hv.2), ?_⟩
      simp [g_crossPt]
  · rintro x ⟨hx, hgx⟩
    set C := convexHull ℝ ((Pp ∪ Finset.image₂ (crossPt g) Pp Pm : Finset E) : Set E) with hC
    have hCc : Convex ℝ C := convex_convexHull ℝ _
    have hsub : convexHull ℝ (Pp : Set E) ⊆ C := convexHull_mono (by simp)
    rcases Pm.eq_empty_or_nonempty with he | hne
    · rw [hP, he] at hx
      exact hsub (by simpa using hx)
    rcases Pp.eq_empty_or_nonempty with he | hne'
    · exfalso
      rw [hP, he] at hx
      have : convexHull ℝ (Pm : Set E) ⊆ {x | g x < 0} :=
        convexHull_min (fun y hy => (Finset.mem_filter.1 hy).2) (convex_halfSpace_lt g.isLinear 0)
      have hlt : g x < 0 := this (by simpa using hx)
      have hge : 0 ≤ g x := hgx
      linarith
    rw [hP, convexHull_union (by simpa using hne') (by simpa using hne), mem_convexJoin] at hx
    obtain ⟨u, hu, v, hv, hxs⟩ := hx
    have s1 : ∀ p ∈ Pp, convexHull ℝ (Pm : Set E) ⊆ {v | g v < 0 ∧ crossPt g p v ∈ C} := by
      intro p hp
      refine convexHull_min ?_ (crossPt_right g hCc (Finset.mem_filter.1 hp).2)
      intro q hq
      refine ⟨(Finset.mem_filter.1 hq).2, subset_convexHull ℝ _ ?_⟩
      simp only [Finset.coe_union, Finset.coe_image₂]
      exact Or.inr ⟨p, hp, q, hq, rfl⟩
    have hgv : g v < 0 := (s1 _ hne'.choose_spec hv).1
    have s2 : convexHull ℝ (Pp : Set E) ⊆ {u | 0 ≤ g u ∧ crossPt g u v ∈ C} :=
      convexHull_min (fun p hp => ⟨(Finset.mem_filter.1 hp).2, (s1 p hp hv).2⟩)
        (crossPt_left g hCc hgv)
    obtain ⟨hgu, hz⟩ := s2 hu
    exact hCc.segment_subset (hsub hu) hz (mem_segment_crossPt g hgu hgv hxs hgx)

end cut

section poly
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

lemma IsPoly.cut {S : Set E} (hS : IsPoly S) (g : E →ₗ[ℝ] ℝ) : IsPoly (S ∩ {x | 0 ≤ g x}) := by
  induction hS with
  | empty => simpa using IsPoly.empty
  | hull P => obtain ⟨Q, hQ⟩ := hull_cut P g; exact hQ ▸ IsPoly.hull Q
  | union _ _ h1 h2 => rw [union_inter_distrib_right]; exact h1.union h2

lemma IsPoly.cutEq [FiniteDimensional ℝ F] {S : Set E} (hS : IsPoly S) (L : E →ₗ[ℝ] F) :
    IsPoly (S ∩ {x | L x = 0}) := by
  let b := Module.finBasis ℝ F
  have : ∀ s : Finset (Fin (Module.finrank ℝ F)),
      IsPoly (S ∩ {x | ∀ i ∈ s, b.repr (L x) i = 0}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hS
    | insert i s _ ih =>
      have h := (ih.cut ((b.coord i).comp L)).cut (-((b.coord i).comp L))
      convert h using 1
      ext x
      simp only [Finset.mem_insert, forall_eq_or_imp, mem_inter_iff, mem_setOf_eq,
        LinearMap.comp_apply, LinearMap.neg_apply, Module.Basis.coord_apply, neg_nonneg]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨⟨⟨a, c⟩, b.ge⟩, b.le⟩
      · rintro ⟨⟨⟨a, c⟩, d⟩, e⟩; exact ⟨a, le_antisymm e d, c⟩
  convert this Finset.univ using 3
  ext x
  constructor
  · intro h i _; simp [h]
  · intro h
    apply b.repr.injective
    ext i; simpa using h i (Finset.mem_univ i)

open Classical in
lemma IsPoly.image {S : Set E} (hS : IsPoly S) (f : E →ᵃ[ℝ] F) : IsPoly (f '' S) := by
  induction hS with
  | empty => simpa using IsPoly.empty
  | hull P =>
    rw [f.image_convexHull]
    have := IsPoly.hull (P.image f)
    simpa using this
  | union _ _ h1 h2 => rw [image_union]; exact h1.union h2

lemma IsPoly.image' {S : Set E} (hS : IsPoly S) (f : E →ₗ[ℝ] F) : IsPoly (f '' S) :=
  hS.image f.toAffineMap

open Classical in
lemma IsPoly.prod {S : Set E} {T : Set F} (hS : IsPoly S) (hT : IsPoly T) : IsPoly (S ×ˢ T) := by
  induction hS with
  | empty => simpa using IsPoly.empty
  | union _ _ h1 h2 => rw [union_prod]; exact h1.union h2
  | hull P =>
    induction hT with
    | empty => simpa using IsPoly.empty
    | union _ _ h1 h2 => rw [prod_union]; exact h1.union h2
    | hull Q =>
      rw [← convexHull_prod, ← Finset.coe_product]
      exact IsPoly.hull _

lemma IsPoly.segment (a b : E) : IsPoly (segment ℝ a b) := by
  classical
  have := IsPoly.hull ({a, b} : Finset E)
  simpa [convexHull_pair] using this

/-- The cone over a polyhedron is a polyhedron. -/
lemma IsPoly.cone {S : Set E} (hS : IsPoly S) (w : E) :
    IsPoly {y | ∃ x ∈ S, ∃ s ∈ Icc (0:ℝ) 1, y = (1 - s) • x + s • w} := by
  classical
  induction hS with
  | empty => simpa using IsPoly.empty
  | union _ _ h1 h2 =>
    convert h1.union h2 using 1
    ext y; simp only [mem_union, mem_setOf_eq, or_and_right, exists_or]
  | hull P =>
    rcases P.eq_empty_or_nonempty with rfl | hne
    · simpa using IsPoly.empty
    convert IsPoly.hull (insert w P) using 1
    rw [Finset.coe_insert, convexHull_insert (by simpa using hne)]
    ext y
    simp only [mem_setOf_eq, convexJoin_singleton_left, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, s, ⟨h0, h1⟩, rfl⟩
      exact ⟨x, hx, s, 1 - s, h0, by linarith, by ring, add_comm _ _⟩
    · rintro ⟨x, hx, a, b, ha, hb, hab, rfl⟩
      refine ⟨x, hx, a, ⟨ha, by linarith⟩, ?_⟩
      rw [show 1 - a = b by linarith, add_comm]

/-- `f` is piecewise linear on `S`: its graph is a compact polyhedron. -/
def PLOn (f : E → F) (S : Set E) : Prop := IsPoly ((fun x => (x, f x)) '' S)

lemma PLOn.dom {f : E → F} {S : Set E} (h : PLOn f S) : IsPoly S := by
  have := IsPoly.image' h (LinearMap.fst ℝ E F)
  rw [image_image] at this
  simpa using this

lemma PLOn.img {f : E → F} {S : Set E} (h : PLOn f S) : IsPoly (f '' S) := by
  have := IsPoly.image' h (LinearMap.snd ℝ E F)
  rw [image_image] at this
  simpa using this

lemma PLOn.congr {f g : E → F} {S : Set E} (h : PLOn f S) (hfg : EqOn f g S) : PLOn g S := by
  unfold PLOn at *
  convert h using 1
  exact image_congr fun x hx => by rw [hfg hx]

lemma PLOn.affine (f : E →ᵃ[ℝ] F) {S : Set E} (hS : IsPoly S) : PLOn f S :=
  hS.image ((AffineMap.id ℝ E).prod f)

lemma PLOn.comp [FiniteDimensional ℝ F] {f : E → F} {g : F → G} {S : Set E} {T : Set F}
    (hf : PLOn f S) (hg : PLOn g T) (h : MapsTo f S T) : PLOn (fun x => g (f x)) S := by
  let L : (E × F) × (F × G) →ₗ[ℝ] F :=
    (LinearMap.snd ℝ E F).comp (LinearMap.fst ℝ _ _) - (LinearMap.fst ℝ F G).comp (LinearMap.snd ℝ _ _)
  let M : (E × F) × (F × G) →ₗ[ℝ] E × G :=
    ((LinearMap.fst ℝ E F).comp (LinearMap.fst ℝ _ _)).prod
      ((LinearMap.snd ℝ F G).comp (LinearMap.snd ℝ _ _))
  have := ((IsPoly.prod hf hg).cutEq L).image' M
  unfold PLOn
  convert this using 1
  ext ⟨x, z⟩
  constructor
  · rintro ⟨x, hx, hh⟩
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨((x, f x), (f x, g (f x))), ⟨⟨⟨x, hx, rfl⟩, ⟨f x, h hx, rfl⟩⟩, by simp [L]⟩, by simp [M]⟩
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨x', hx, h1⟩, ⟨y', hy, h2⟩⟩, h3⟩, h4⟩
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    simp only [L, mem_setOf_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, sub_eq_zero] at h3
    simp only [M, LinearMap.prod_apply, Pi.prod, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨x', hx, by simp [h3]⟩

lemma PLOn.mono [FiniteDimensional ℝ E] {f : E → F} {S T : Set E} (hf : PLOn f T) (hS : IsPoly S)
    (h : S ⊆ T) : PLOn f S :=
  (PLOn.affine (AffineMap.id ℝ E) hS).comp hf h

lemma PLOn.pair [FiniteDimensional ℝ E] {f : E → F} {g : E → G} {S : Set E}
    (hf : PLOn f S) (hg : PLOn g S) : PLOn (fun x => (f x, g x)) S := by
  let L : (E × F) × (E × G) →ₗ[ℝ] E :=
    (LinearMap.fst ℝ E F).comp (LinearMap.fst ℝ _ _) - (LinearMap.fst ℝ E G).comp (LinearMap.snd ℝ _ _)
  let M : (E × F) × (E × G) →ₗ[ℝ] E × (F × G) :=
    ((LinearMap.fst ℝ E F).comp (LinearMap.fst ℝ _ _)).prod
      (((LinearMap.snd ℝ E F).comp (LinearMap.fst ℝ _ _)).prod
      ((LinearMap.snd ℝ E G).comp (LinearMap.snd ℝ _ _)))
  have := ((IsPoly.prod hf hg).cutEq L).image' M
  unfold PLOn
  convert this using 1
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨x, hx, hh⟩
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact ⟨((x, f x), (x, g x)), ⟨⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, by simp [L]⟩, by simp [M]⟩
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨x', hx, h1⟩, ⟨y', hy, h2⟩⟩, h3⟩, h4⟩
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    simp only [L, mem_setOf_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, sub_eq_zero] at h3
    simp only [M, LinearMap.prod_apply, Pi.prod, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl, rfl⟩ := h4
    exact ⟨x', hx, by simp [h3]⟩

lemma PLOn.postAffine {f : E → F} {S : Set E} (hf : PLOn f S) (a : F →ᵃ[ℝ] G) :
    PLOn (fun x => a (f x)) S := by
  have := IsPoly.image hf (((LinearMap.fst ℝ E F).toAffineMap).prod
    (a.comp (LinearMap.snd ℝ E F).toAffineMap))
  rw [image_image] at this
  exact this

lemma PLOn.postLin {f : E → F} {S : Set E} (hf : PLOn f S) (a : F →ₗ[ℝ] G) :
    PLOn (fun x => a (f x)) S := hf.postAffine a.toAffineMap

lemma PLOn.add [FiniteDimensional ℝ E] {f g : E → F} {S : Set E}
    (hf : PLOn f S) (hg : PLOn g S) : PLOn (fun x => f x + g x) S :=
  (hf.pair hg).postLin (LinearMap.fst ℝ F F + LinearMap.snd ℝ F F)

lemma PLOn.sub [FiniteDimensional ℝ E] {f g : E → F} {S : Set E}
    (hf : PLOn f S) (hg : PLOn g S) : PLOn (fun x => f x - g x) S :=
  (hf.pair hg).postLin (LinearMap.fst ℝ F F - LinearMap.snd ℝ F F)

lemma PLOn.smul_const {f : E → ℝ} {S : Set E} (hf : PLOn f S) (d : F) :
    PLOn (fun x => f x • d) S := hf.postLin (LinearMap.toSpanSingleton ℝ F d)

lemma PLOn.const_mul {f : E → ℝ} {S : Set E} (hf : PLOn f S) (c : ℝ) :
    PLOn (fun x => c * f x) S := hf.postLin (LinearMap.mulLeft ℝ c)

lemma PLOn.max [FiniteDimensional ℝ E] {f g : E → ℝ} {S : Set E}
    (hf : PLOn f S) (hg : PLOn g S) : PLOn (fun x => Max.max (f x) (g x)) S := by
  let D : E × (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)
  let M1 : E × (ℝ × ℝ) →ₗ[ℝ] E × ℝ :=
    (LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _))
  let M2 : E × (ℝ × ℝ) →ₗ[ℝ] E × ℝ :=
    (LinearMap.fst ℝ _ _).prod ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _))
  have h : IsPoly ((fun x => (x, (f x, g x))) '' S) := hf.pair hg
  have := ((h.cut D).image' M1).union ((h.cut (-D)).image' M2)
  unfold PLOn
  convert this using 1
  ext ⟨x, z⟩
  constructor
  · rintro ⟨x, hx, hh⟩
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rcases le_total (g x) (f x) with h | h
    · left; exact ⟨(x, f x, g x), ⟨⟨x, hx, rfl⟩, by simp [D, h]⟩, by simp [M1, h]⟩
    · right; exact ⟨(x, f x, g x), ⟨⟨x, hx, rfl⟩, by simp [D, h]⟩, by simp [M2, h]⟩
  · rintro (⟨_, ⟨⟨x', hx, rfl⟩, h3⟩, h4⟩ | ⟨_, ⟨⟨x', hx, rfl⟩, h3⟩, h4⟩)
    · simp [D] at h3
      simp [M1] at h4
      exact ⟨x', hx, by simp [← h4.1, ← h4.2, h3]⟩
    · simp [D] at h3
      simp [M2] at h4
      exact ⟨x', hx, by simp [← h4.1, ← h4.2, h3]⟩

/-- The inverse of an injective PL map is PL. -/
lemma PLOn.inv {f : E → F} {g : F → E} {S : Set E} (hf : PLOn f S) (h : ∀ x ∈ S, g (f x) = x) :
    PLOn g (f '' S) := by
  have := IsPoly.image' hf ((LinearMap.snd ℝ E F).prod (LinearMap.fst ℝ E F))
  unfold PLOn
  convert this using 1
  rw [image_image, image_image]
  exact image_congr fun x hx => by simp [h x hx]

/-- PL Lojasiewicz inequality: check it at the finitely many vertices. -/
lemma PLOn.loj [FiniteDimensional ℝ E] {e r : E → ℝ} {S : Set E} (he : PLOn e S) (hr : PLOn r S)
    (hr0 : ∀ x ∈ S, 0 ≤ r x) (h : ∀ x ∈ S, r x = 0 → e x ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, e x ≤ C * r x := by
  have key : ∀ T : Set (E × (ℝ × ℝ)), IsPoly T → (∀ z ∈ T, 0 ≤ z.2.2 ∧ (z.2.2 = 0 → z.2.1 ≤ 0)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, z.2.1 ≤ C * z.2.2 := by
    intro T hT
    induction hT with
    | empty => intro _; exact ⟨0, le_rfl, by simp⟩
    | union _ _ h1 h2 =>
      intro h
      obtain ⟨C1, h10, h1⟩ := h1 fun z hz => h z (Or.inl hz)
      obtain ⟨C2, h20, h2⟩ := h2 fun z hz => h z (Or.inr hz)
      refine ⟨Max.max C1 C2, le_max_of_le_left h10, ?_⟩
      rintro z (hz | hz)
      · exact (h1 z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h z (Or.inl hz)).1)
      · exact (h2 z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h z (Or.inr hz)).1)
    | hull P =>
      intro h
      have hP : ∀ z ∈ P, 0 ≤ z.2.2 ∧ (z.2.2 = 0 → z.2.1 ≤ 0) := fun z hz =>
        h z (subset_convexHull ℝ _ hz)
      refine ⟨∑ z ∈ P, |z.2.1| / z.2.2, Finset.sum_nonneg fun z hz =>
        div_nonneg (abs_nonneg _) (hP z hz).1, ?_⟩
      set C := ∑ z ∈ P, |z.2.1| / z.2.2 with hCdef
      let L : E × (ℝ × ℝ) →ₗ[ℝ] ℝ :=
        (C • LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)
      have hL : ∀ z, L z = C * z.2.2 - z.2.1 := fun z => rfl
      have : convexHull ℝ (P : Set (E × (ℝ × ℝ))) ⊆ {z | 0 ≤ L z} := by
        refine convexHull_min ?_ (convex_halfSpace_ge L.isLinear 0)
        intro z hz
        have hz' := hP z hz
        rw [mem_setOf_eq, hL, sub_nonneg]
        rcases hz'.1.eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero]; exact hz'.2 h0.symm
        · have : |z.2.1| / z.2.2 ≤ C := Finset.single_le_sum
            (f := fun z : E × (ℝ × ℝ) => |z.2.1| / z.2.2)
            (fun z hz => div_nonneg (abs_nonneg _) (hP z hz).1) hz
          rw [div_le_iff₀ hpos] at this
          exact (le_abs_self _).trans this
      intro z hz
      have := this hz
      rw [mem_setOf_eq, hL, sub_nonneg] at this
      exact this
  obtain ⟨C, hC0, hC⟩ := key _ (he.pair hr) (by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨hr0 x hx, h x hx⟩)
  exact ⟨C, hC0, fun x hx => hC _ ⟨x, hx, rfl⟩⟩

end poly
/-- Finite unions of segments. -/
inductive IsSegU {E : Type*} [AddCommGroup E] [Module ℝ E] : Set E → Prop
  | empty : IsSegU ∅
  | seg (a b : E) : IsSegU (segment ℝ a b)
  | union {S T : Set E} : IsSegU S → IsSegU T → IsSegU (S ∪ T)

lemma IsSegU.toPoly {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} (h : IsSegU S) :
    IsPoly S := by
  induction h with
  | empty => exact .empty
  | seg a b => exact .segment a b
  | union _ _ h1 h2 => exact h1.union h2

lemma IsSegU.image {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {S : Set E} (h : IsSegU S) (f : E →ₗ[ℝ] F) : IsSegU (f '' S) := by
  induction h with
  | empty => simpa using IsSegU.empty
  | seg a b =>
    have := image_segment ℝ f.toAffineMap a b
    simp only [LinearMap.coe_toAffineMap] at this
    rw [this]; exact .seg _ _
  | union _ _ h1 h2 => rw [image_union]; exact h1.union h2

/-- Globally Lipschitz functions that are PL on every compact polyhedron. -/
structure PLG {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  lip : ∃ L, LipschitzWith L f
  pl : ∀ S, IsPoly S → PLOn f S

/-- `f` on the boundary circle extends to an embedded PL disk in `U`. -/
def Fill (U : Set Ambient) (f : Plane → Ambient) : Prop :=
  ∃ F : Plane → Ambient, PLOn F disk ∧ InjOn F disk ∧ MapsTo F disk U ∧ EqOn F f (frontier disk)


section plg
variable {n : ℕ}

lemma PLG.lin (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : PLG (fun x => L x) :=
  ⟨⟨_, L.lipschitz⟩, fun _ hS => PLOn.affine L.toLinearMap.toAffineMap hS⟩

lemma PLG.const (c : ℝ) : PLG (fun _ : EuclideanSpace ℝ (Fin n) => c) :=
  ⟨⟨0, LipschitzWith.const c⟩, fun _ hS => PLOn.affine (AffineMap.const ℝ _ c) hS⟩

lemma PLG.add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) (hg : PLG g) :
    PLG (fun x => f x + g x) := by
  obtain ⟨L, hL⟩ := hf.lip
  obtain ⟨M, hM⟩ := hg.lip
  exact ⟨⟨_, hL.add hM⟩, fun S hS => (hf.pl S hS).add (hg.pl S hS)⟩

lemma PLG.sub {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) (hg : PLG g) :
    PLG (fun x => f x - g x) := by
  obtain ⟨L, hL⟩ := hf.lip
  obtain ⟨M, hM⟩ := hg.lip
  exact ⟨⟨_, hL.sub hM⟩, fun S hS => (hf.pl S hS).sub (hg.pl S hS)⟩

lemma PLG.const_mul {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) (c : ℝ) :
    PLG (fun x => c * f x) := by
  obtain ⟨L, hL⟩ := hf.lip
  refine ⟨⟨‖c‖₊ * L, ?_⟩, fun S hS => (hf.pl S hS).const_mul c⟩
  exact (lipschitzWith_smul c).comp hL

lemma PLG.max {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) (hg : PLG g) :
    PLG (fun x => Max.max (f x) (g x)) := by
  obtain ⟨L, hL⟩ := hf.lip
  obtain ⟨M, hM⟩ := hg.lip
  exact ⟨⟨_, hL.max hM⟩, fun S hS => (hf.pl S hS).max (hg.pl S hS)⟩

lemma PLG.neg {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) : PLG (fun x => - f x) := by
  simpa using (PLG.const 0).sub hf

lemma PLG.min {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) (hg : PLG g) :
    PLG (fun x => Min.min (f x) (g x)) := by
  have := (hf.neg.max hg.neg).neg
  simpa [max_neg_neg] using this

lemma PLG.abs {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : PLG f) : PLG (fun x => |f x|) :=
  hf.max hf.neg

lemma PLG.sum {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, PLG (f i)) : PLG (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PLG.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

lemma PLG.coord (i : Fin n) : PLG (fun x : EuclideanSpace ℝ (Fin n) => x i) :=
  PLG.lin (EuclideanSpace.proj i)

lemma norm_le_sum_abs (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- PL bump at `c`. -/
lemma exists_bump (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, PLG ψ ∧ ψ c = 1 ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      ∀ x, ψ x ≠ 0 → dist x c < r := by
  refine ⟨fun x => Max.max 0 (1 - r⁻¹ * ∑ i, |x i - c i|), ?_, ?_, ?_, ?_, ?_⟩
  · exact (PLG.const 0).max ((PLG.const 1).sub
      ((PLG.sum _ fun i _ => ((PLG.coord i).sub (PLG.const _)).abs).const_mul _))
  · simp
  · intro x; exact le_max_left _ _
  · intro x
    refine max_le zero_le_one ?_
    have : 0 ≤ r⁻¹ * ∑ i, |x i - c i| :=
      mul_nonneg (inv_nonneg.2 hr.le) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    linarith
  · intro x hx
    have h1 : 0 < 1 - r⁻¹ * ∑ i, |x i - c i| := by
      by_contra h
      exact hx (max_eq_left (not_lt.1 h))
    have h2 : ‖x - c‖ ≤ ∑ i, |x i - c i| := by simpa using norm_le_sum_abs (x - c)
    rw [dist_eq_norm]
    refine h2.trans_lt ?_
    rw [sub_pos, inv_mul_lt_iff₀ hr, mul_one] at h1
    exact h1

/-- PL cutoff: at least `1` on `K`, zero off `U`. -/
lemma exists_cutoff {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, PLG ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ∈ K, 1 ≤ ψ x) ∧ ∀ x ∉ U, ψ x = 0 := by
  refine hK.induction_on (p := fun K => ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, PLG ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ (∀ x ∈ K, 1 ≤ ψ x) ∧ ∀ x ∉ U, ψ x = 0) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0, PLG.const 0, by simp, by simp, by simp⟩
  · rintro s t hst ⟨ψ, h1, h2, h3, h4⟩
    exact ⟨ψ, h1, h2, fun x hx => h3 x (hst hx), h4⟩
  · rintro s t ⟨ψ, h1, h2, h3, h4⟩ ⟨φ, g1, g2, g3, g4⟩
    refine ⟨_, h1.max g1, fun x => le_max_of_le_left (h2 x), ?_, fun x hx => by
      simp [h4 x hx, g4 x hx]⟩
    rintro x (hx | hx)
    · exact le_max_of_le_left (h3 x hx)
    · exact le_max_of_le_right (g3 x hx)
  · intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x (hKU hx)
    obtain ⟨ψ, h1, h2, h3, -, h5⟩ := exists_bump x hr
    obtain ⟨L, hL⟩ := h1.lip
    refine ⟨{y | 1 / 2 < ψ y}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hL.continuous).mem_nhds (by simp [h2]; norm_num)),
      fun y => 2 * ψ y, h1.const_mul 2, fun y => by have := h3 y; positivity, ?_, ?_⟩
    · intro y hy
      have : 1 / 2 < ψ y := hy
      linarith
    · intro y hy
      by_contra h
      exact hy (hrU (h5 y (by intro h0; simp [h0] at h)))

/-- Finite PL partition of unity on a compact set, with small supports. -/
lemma exists_partition {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) {η : ℝ}
    (hη : 0 < η) : ∃ (s : Finset (EuclideanSpace ℝ (Fin n)))
      (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ), (∀ c ∈ s, c ∈ C) ∧
      (∀ c ∈ s, PLG (β c)) ∧ (∀ c ∈ s, ∀ y, 0 ≤ β c y) ∧ (∀ y ∈ C, ∑ c ∈ s, β c y = 1) ∧
      ∀ c ∈ s, ∀ y, β c y ≠ 0 → dist y c < η := by
  classical
  choose ψ h1 h2 h3 h4 h5 using fun c : EuclideanSpace ℝ (Fin n) => exists_bump c hη
  have hcont : ∀ c, Continuous (ψ c) := fun c => (h1 c).lip.choose_spec.continuous
  obtain ⟨s, hsC, hs⟩ := hC.elim_nhds_subcover (fun c => {y | 1 / 2 < ψ c y}) (fun c _ =>
    (isOpen_lt continuous_const (hcont c)).mem_nhds (by simp [h2]; norm_num))
  have key : ∀ t : Finset (EuclideanSpace ℝ (Fin n)),
      ∃ (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ c ∈ t, PLG (β c)) ∧ (∀ c ∈ t, ∀ y, 0 ≤ β c y) ∧
      (∀ c ∈ t, ∀ y, β c y ≠ 0 → dist y c < η) ∧ PLG (fun y => ∑ c ∈ t, β c y) ∧
      (∀ y, ∑ c ∈ t, β c y ≤ 1) ∧ ∀ c ∈ t, ∀ y, Min.min 1 (2 * ψ c y) ≤ ∑ c ∈ t, β c y := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, by simp, by simp, by simp, by simpa using PLG.const 0,
        by simp, by simp⟩
    | insert a t ha ih =>
      obtain ⟨β, g1, g2, g3, g4, g5, g6⟩ := ih
      set S : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∑ c ∈ t, β c y with hS
      have hS0 : ∀ y, 0 ≤ S y := fun y => Finset.sum_nonneg fun c hc => g2 c hc y
      let θ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Max.max (S y) (Min.min 1 (2 * ψ a y))
      have hθ : PLG θ := g4.max ((PLG.const 1).min ((h1 a).const_mul 2))
      have hne : ∀ c ∈ t, c ≠ a := fun c hc h => ha (h ▸ hc)
      have hsum : ∀ y, ∑ c ∈ insert a t, (Function.update β a (fun y => θ y - S y)) c y = θ y := by
        intro y
        rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl
          (fun c hc => by rw [Function.update_of_ne (hne c hc)])]
        simp only [hS]; ring
      refine ⟨Function.update β a (fun y => θ y - S y), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · rw [Function.update_self]; exact hθ.sub g4
        · rw [Function.update_of_ne (hne c hc)]; exact g1 c hc
      · intro c hc y
        rcases Finset.mem_insert.1 hc with rfl | hc
        · rw [Function.update_self]; exact sub_nonneg.2 (le_max_left _ _)
        · rw [Function.update_of_ne (hne c hc)]; exact g2 c hc y
      · intro c hc y hy
        rcases Finset.mem_insert.1 hc with rfl | hc
        · rw [Function.update_self] at hy
          refine h5 c y fun h0 => hy ?_
          simp [θ, h0, hS0 y]
        · rw [Function.update_of_ne (hne c hc)] at hy; exact g3 c hc y hy
      · simp only [hsum]; exact hθ
      · intro y; rw [hsum]; exact max_le (g5 y) (min_le_left _ _)
      · intro c hc y
        rw [hsum]
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact le_max_right _ _
        · exact (g6 c hc y).trans (le_max_left _ _)
  obtain ⟨β, g1, g2, g3, g4, g5, g6⟩ := key s
  refine ⟨s, β, hsC, g1, g2, ?_, g3⟩
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hs hy)
  refine le_antisymm (g5 y) (le_trans ?_ (g6 c hc y))
  have : 1 / 2 < ψ c y := hyc
  exact le_min le_rfl (by linarith)

end plg

lemma IsPoly.isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (h : IsPoly S) : IsCompact S := by
  induction h with
  | empty => exact isCompact_empty
  | hull P => exact P.finite_toSet.isCompact_convexHull ℝ
  | union _ _ h1 h2 => exact h1.union h2

lemma exists_poly_superset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : ∃ Q, IsPoly Q ∧ K ⊆ Q := by
  classical
  refine hK.induction_on (p := fun K => ∃ Q, IsPoly Q ∧ K ⊆ Q) ⟨∅, .empty, le_rfl⟩ ?_ ?_ ?_
  · rintro s t hst ⟨Q, h, h'⟩; exact ⟨Q, h, hst.trans h'⟩
  · rintro s t ⟨Q, h, h'⟩ ⟨R, g, g'⟩; exact ⟨_, h.union g, union_subset_union h' g'⟩
  · intro x _
    obtain ⟨b, hb, -⟩ := exists_mem_interior_convexHull_affineBasis (s := (univ : Set E))
      (x := x) Filter.univ_mem
    refine ⟨convexHull ℝ (range b), mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hb),
      _, ?_, le_rfl⟩
    have := IsPoly.hull (Finset.univ.image b)
    simpa using this

/-- PL extension from a finite union of segments, with support in `U`. -/
theorem extend {n : ℕ} {b : EuclideanSpace ℝ (Fin n) → ℝ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hseg : IsSegU ((fun x => (x, b x)) '' K)) :
    ∃ l, PLG l ∧ EqOn l b K ∧ ∀ x ∉ U, l x = 0 := by
  have hb : PLOn b K := hseg.toPoly
  have hK : IsPoly K := hb.dom
  obtain ⟨c1, hc1, hc1'⟩ := PLOn.loj hb ((PLG.const (n := n) 1).pl K hK) (by simp) (by simp)
  obtain ⟨c2, hc2, hc2'⟩ := PLOn.loj (hb.const_mul (-1)) ((PLG.const (n := n) 1).pl K hK)
    (by simp) (by simp)
  have key : ∀ T : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsSegU T →
      T ⊆ (fun x => (x, b x)) '' K →
      ∃ g, PLG g ∧ (∀ x ∈ K, g x ≤ b x) ∧ ∀ z ∈ T, g z.1 = z.2 := by
    intro T hT
    induction hT with
    | empty =>
      intro _
      refine ⟨fun _ => -c2, PLG.const _, fun x hx => ?_, by simp⟩
      have := hc2' x hx
      linarith
    | union _ _ h1 h2 =>
      intro h
      obtain ⟨g1, a1, b1, d1⟩ := h1 (subset_union_left.trans h)
      obtain ⟨g2, a2, b2, d2⟩ := h2 (subset_union_right.trans h)
      refine ⟨_, a1.max a2, fun x hx => max_le (b1 x hx) (b2 x hx), ?_⟩
      rintro z hz
      obtain ⟨x, hx, rfl⟩ := h hz
      rcases hz with hz | hz
      · have e := d1 _ hz
        have := b2 x hx
        simp only at e ⊢
        rw [e]; exact max_eq_left this
      · have e := d2 _ hz
        have := b1 x hx
        simp only at e ⊢
        rw [e]; exact max_eq_right this
    | seg z w =>
      intro h
      obtain ⟨p, hp, hpz⟩ := h (left_mem_segment ℝ z w)
      obtain ⟨q, hq, hqw⟩ := h (right_mem_segment ℝ z w)
      have hT : ∀ τ ∈ Icc (0:ℝ) 1, p + τ • (q - p) ∈ K ∧
          b (p + τ • (q - p)) = b p + τ * (b q - b p) := by
        intro τ hτ
        have : z + τ • (w - z) ∈ segment ℝ z w := by
          rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩
        obtain ⟨x, hx, hxe⟩ := h this
        rw [← hpz, ← hqw] at hxe
        simp only [Prod.ext_iff, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add,
          Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hxe
        rw [← hxe.1]; exact ⟨hx, hxe.2⟩
      let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
        (‖q - p‖ ^ 2)⁻¹ * (innerSL ℝ (q - p) x - innerSL ℝ (q - p) p)
      have hu : PLG u := ((PLG.lin _).sub (PLG.const _)).const_mul _
      have hup : ∀ τ : ℝ, q ≠ p → u (p + τ • (q - p)) = τ := by
        intro τ hne
        have : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
        simp only [u, innerSL_apply_apply, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp; ring
      let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
        Max.max 0 (Max.max (- u x) (u x - 1)) + ∑ i, |x i - p i - (q i - p i) * u x|
      have hρ : PLG ρ := ((PLG.const 0).max (hu.neg.max (hu.sub (PLG.const 1)))).add
        (PLG.sum _ fun i _ => (((PLG.coord i).sub (PLG.const _)).sub (hu.const_mul _)).abs)
      have hsum0 : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, |x i - p i - (q i - p i) * u x| :=
        fun x => Finset.sum_nonneg fun i _ => abs_nonneg _
      have hρ0 : ∀ x, 0 ≤ ρ x := fun x => add_nonneg (le_max_left _ _) (hsum0 x)
      have hρz : ∀ x, ρ x = 0 → u x ∈ Icc (0:ℝ) 1 ∧ x = p + u x • (q - p) := by
        intro x hx
        have h1 := (add_eq_zero_iff_of_nonneg (le_max_left _ _) (hsum0 x)).1 hx
        have h2 := h1.1.le
        simp only [max_le_iff] at h2
        refine ⟨⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩, ?_⟩
        ext i
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).1 h1.2 i
          (Finset.mem_univ i)
        rw [abs_eq_zero] at h3
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linarith
      let a : EuclideanSpace ℝ (Fin n) → ℝ := fun x => b p + (b q - b p) * u x
      have ha : PLG a := (PLG.const _).add (hu.const_mul _)
      obtain ⟨C, hC, hC'⟩ := PLOn.loj ((ha.pl K hK).sub hb) (hρ.pl K hK) (fun x _ => hρ0 x) (by
        intro x hx h0
        obtain ⟨h1, h2⟩ := hρz x h0
        have h3 := (hT _ h1).2
        rw [← h2] at h3
        simp only [a]; rw [h3]; linarith)
      refine ⟨fun x => a x - C * ρ x, ha.sub (hρ.const_mul C), fun x hx => ?_, ?_⟩
      · have := hC' x hx; linarith
      · intro y hy
        rw [segment_eq_image'] at hy
        obtain ⟨τ, hτ, rfl⟩ := hy
        rw [← hpz, ← hqw]
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add,
          Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        by_cases hne : q = p
        · subst hne
          have hu0 : u q = 0 := by simp [u]
          have : ρ q = 0 := by simp [ρ, hu0]
          simp [this, a, hu0]
        · have e1 := hup τ hne
          have : ρ (p + τ • (q - p)) = 0 := by
            simp only [ρ, e1, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            have hz : ∀ i, p i + τ * (q i - p i) - p i - (q i - p i) * τ = 0 := fun i => by ring
            simp only [hz, abs_zero, Finset.sum_const_zero, add_zero]
            exact max_eq_left (max_le (by linarith [hτ.1]) (by linarith [hτ.2]))
          rw [this]; simp only [a, e1]; ring
  obtain ⟨g, hg, -, hge⟩ := key _ hseg le_rfl
  obtain ⟨ψ, p1, p2, p3, p4⟩ := exists_cutoff hK.isCompact hU hKU
  have p1' := p1.const_mul (c1 + c2)
  refine ⟨fun x => Max.max (-((c1 + c2) * ψ x)) (Min.min ((c1 + c2) * ψ x) (g x)),
    p1'.neg.max (p1'.min hg), ?_, ?_⟩
  · intro x hx
    have e : g x = b x := hge (x, b x) ⟨x, hx, rfl⟩
    have h1 := hc1' x hx
    have h2 := hc2' x hx
    have h3 : c1 + c2 ≤ (c1 + c2) * ψ x := le_mul_of_one_le_right (by linarith) (p3 x hx)
    simp only [e]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · intro x hx
    simp only [p4 x hx, mul_zero, neg_zero]
    exact max_eq_left (min_le_left _ _)


/-! ### Generic directions and points avoid finitely many proper linear or affine subspaces -/

lemma null_span (a b c : Ambient) :
    MeasureTheory.volume ((Submodule.span ℝ {a, b, c} : Submodule ℝ Ambient) : Set Ambient) = 0 := by
  apply MeasureTheory.Measure.addHaar_submodule
  intro h
  have h1 : Module.finrank ℝ (Submodule.span ℝ (range ![a, b, c])) ≤ 3 := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) ![a, b, c]
  have h2 : range ![a, b, c] = {a, b, c} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
    tauto
  rw [h2, h, finrank_top, finrank_euclideanSpace_fin] at h1
  omega

lemma seg_sub {a b x : Ambient} (hx : x ∈ segment ℝ a b) : ∃ t : ℝ, x = a + t • (b - a) := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, -, rfl⟩ := hx
  exact ⟨t, rfl⟩

lemma null_dir {S T : Set Ambient} (hS : IsSegU S) (hT : IsSegU T) :
    MeasureTheory.volume {d : Ambient | ∃ x ∈ S, ∃ y ∈ T, ∃ r : ℝ, d = r • (x - y)} = 0 := by
  induction hS with
  | empty => simp
  | union _ _ h1 h2 =>
    refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null h1 h2)
    rintro d ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  | seg a b =>
    induction hT with
    | empty => simp
    | union _ _ h1 h2 =>
      refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null h1 h2)
      rintro d ⟨x, hx, y, hy | hy, h⟩
      · exact Or.inl ⟨x, hx, y, hy, h⟩
      · exact Or.inr ⟨x, hx, y, hy, h⟩
    | seg c e =>
      refine MeasureTheory.measure_mono_null ?_ (null_span (b - a) (c - a) (e - a))
      rintro d ⟨x, hx, y, hy, r, rfl⟩
      obtain ⟨t, rfl⟩ := seg_sub hx
      obtain ⟨s, rfl⟩ := seg_sub hy
      refine Submodule.smul_mem _ _ ?_
      rw [show a + t • (b - a) - (c + s • (e - c)) =
        t • (b - a) - (c - a) - s • ((e - a) - (c - a)) by module]
      have m1 : b - a ∈ Submodule.span ℝ {b - a, c - a, e - a} := Submodule.subset_span (by simp)
      have m2 : c - a ∈ Submodule.span ℝ {b - a, c - a, e - a} := Submodule.subset_span (by simp)
      have m3 : e - a ∈ Submodule.span ℝ {b - a, c - a, e - a} := Submodule.subset_span (by simp)
      exact sub_mem (sub_mem (Submodule.smul_mem _ _ m1) m2) (Submodule.smul_mem _ _ (sub_mem m3 m2))

lemma null_pt {S T : Set Ambient} (hS : IsSegU S) (hT : IsSegU T) :
    MeasureTheory.volume {z : Ambient | ∃ x ∈ S, ∃ y ∈ T, ∃ r : ℝ, z = x + r • (y - x)} = 0 := by
  induction hS with
  | empty => simp
  | union _ _ h1 h2 =>
    refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null h1 h2)
    rintro d ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  | seg a b =>
    induction hT with
    | empty => simp
    | union _ _ h1 h2 =>
      refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null h1 h2)
      rintro d ⟨x, hx, y, hy | hy, h⟩
      · exact Or.inl ⟨x, hx, y, hy, h⟩
      · exact Or.inr ⟨x, hx, y, hy, h⟩
    | seg c e =>
      have h0 := null_span (b - a) (c - a) (e - a)
      rw [← MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-a)] at h0
      refine MeasureTheory.measure_mono_null ?_ h0
      rintro d ⟨x, hx, y, hy, r, rfl⟩
      obtain ⟨t, rfl⟩ := seg_sub hx
      obtain ⟨s, rfl⟩ := seg_sub hy
      have m1 : b - a ∈ Submodule.span ℝ {b - a, c - a, e - a} := Submodule.subset_span (by simp)
      have m2 : c - a ∈ Submodule.span ℝ {b - a, c - a, e - a} := Submodule.subset_span (by simp)
      have m3 : e - a ∈ Submodule.span ℝ {b - a, c - a, e - a} := Submodule.subset_span (by simp)
      show a + t • (b - a) + r • (c + s • (e - c) - (a + t • (b - a))) + -a ∈
        Submodule.span ℝ {b - a, c - a, e - a}
      rw [show a + t • (b - a) + r • (c + s • (e - c) - (a + t • (b - a))) + -a =
        t • (b - a) + r • ((c - a) + s • ((e - a) - (c - a)) - t • (b - a)) by module]
      exact add_mem (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ (sub_mem (add_mem m2
        (Submodule.smul_mem _ _ (sub_mem m3 m2))) (Submodule.smul_mem _ _ m1)))

lemma exists_near_of_null {N : Set Ambient} (hN : MeasureTheory.volume N = 0) (v : Ambient) {δ : ℝ}
    (hδ : 0 < δ) : ∃ d, ‖d - v‖ < δ ∧ d ∉ N := by
  by_contra! h
  have : MeasureTheory.volume (Metric.ball v δ) = 0 :=
    MeasureTheory.measure_mono_null (fun x hx => h x (by simpa [dist_eq_norm] using hx)) hN
  exact (Metric.measure_ball_pos MeasureTheory.volume v hδ).ne' this

lemma exists_dir {K : Set Ambient} (hK : IsSegU K) (v : Ambient) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, ‖d - v‖ < δ ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, d ≠ r • (x - y) := by
  obtain ⟨d, h1, h2⟩ := exists_near_of_null (null_dir hK hK) v hδ
  exact ⟨d, h1, fun x hx y hy r h => h2 ⟨x, hx, y, hy, r, h⟩⟩

lemma exists_pt {K : Set Ambient} (hK : IsSegU K) (v : Ambient) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z, ‖z - v‖ < δ ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, z ≠ x + r • (y - x) := by
  obtain ⟨d, h1, h2⟩ := exists_near_of_null (null_pt hK hK) v hδ
  exact ⟨d, h1, fun x hx y hy r h => h2 ⟨x, hx, y, hy, r, h⟩⟩

/-! ### The triangle -/

/-- barycentre -/
noncomputable def ctr : Plane := !₂[1/3, 1/3]

/-- three times the least barycentric coordinate -/
noncomputable def rad (x : Plane) : ℝ := 3 * min (min (x 0) (x 1)) (1 - x 0 - x 1)

lemma mem_disk {x : Plane} : x ∈ disk ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  unfold disk
  constructor
  · intro h
    have hc : Convex ℝ {x : Plane | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
      rintro x ⟨h1, h2, h3⟩ y ⟨g1, g2, g3⟩ a b ha hb hab
      simp only [mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, by positivity, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left g3 hb]
    refine convexHull_min ?_ hc h
    rintro y (rfl | rfl | rfl) <;> simp
  · rintro ⟨h1, h2, h3⟩
    rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin]
    simp only [mem_singleton_iff, exists_eq_left]
    by_cases h0 : x 0 + x 1 = 0
    · refine ⟨_, left_mem_segment ℝ _ _, ?_⟩
      have : x = 0 := by
        ext i; fin_cases i
        · simp; linarith
        · simp; linarith
      rw [this]; exact left_mem_segment ℝ _ _
    · have hpos : 0 < x 0 + x 1 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine ⟨(x 0 / (x 0 + x 1)) • EuclideanSpace.single 0 1 +
        (x 1 / (x 0 + x 1)) • EuclideanSpace.single 1 1,
        ⟨_, _, by positivity, by positivity, by field_simp, rfl⟩,
        ⟨1 - (x 0 + x 1), x 0 + x 1, by linarith, hpos.le, by ring, ?_⟩⟩
      ext i; fin_cases i
      · simp; field_simp
      · simp; field_simp

lemma mem_bd {x : Plane} : x ∈ frontier disk ↔ x ∈ disk ∧ rad x = 0 := by
  have hcl : IsClosed disk := by
    have : disk = {x : Plane | 0 ≤ x 0} ∩ ({x : Plane | 0 ≤ x 1} ∩ {x : Plane | x 0 + x 1 ≤ 1}) := by
      ext x; exact mem_disk
    rw [this]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const))
  rw [hcl.frontier_eq, mem_diff]
  refine and_congr_right fun hx => ?_
  have hx' := mem_disk.1 hx
  constructor
  · intro h
    by_contra hne
    apply h
    have hm : 0 ≤ rad x := by
      unfold rad
      have : 0 ≤ min (min (x 0) (x 1)) (1 - x 0 - x 1) :=
        le_min (le_min hx'.1 hx'.2.1) (by linarith [hx'.2.2])
      linarith
    have hm : 0 < rad x := lt_of_le_of_ne hm (Ne.symm hne)
    rw [mem_interior]
    refine ⟨{y | 0 < rad y}, ?_, isOpen_lt continuous_const (by unfold rad; fun_prop), hm⟩
    intro y hy
    have hy' : 0 < rad y := hy
    unfold rad at hy'
    have h1 : 0 < min (min (y 0) (y 1)) (1 - y 0 - y 1) := by linarith
    simp only [lt_min_iff] at h1
    exact mem_disk.2 ⟨h1.1.1.le, h1.1.2.le, by linarith [h1.2]⟩
  · intro h hint
    -- push `x` away from the centre
    have hc : Filter.Tendsto (fun t : ℝ => x + t • (x - ctr)) (nhds 0) (nhds x) := by
      have : Continuous (fun t : ℝ => x + t • (x - ctr)) := by fun_prop
      simpa using this.tendsto 0
    have hev := hc.eventually (mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    have := hb (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have := mem_disk.1 this
    simp only [ctr, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    simp at this
    unfold rad at h
    have h' : min (min (x 0) (x 1)) (1 - x 0 - x 1) = 0 := by linarith
    obtain ⟨t1, t2, t3⟩ := this
    rcases min_choice (min (x 0) (x 1)) (1 - x 0 - x 1) with e | e
    · rcases min_choice (x 0) (x 1) with e' | e'
      · have : x 0 = 0 := by rw [← e', ← e, h']
        rw [this] at t1; linarith
      · have : x 1 = 0 := by rw [← e', ← e, h']
        rw [this] at t2; linarith
    · have : x 1 = 1 - x 0 := by linarith
      rw [this] at t3; linarith

lemma rad_mem {x : Plane} (hx : x ∈ disk) : rad x ∈ Icc (0:ℝ) 1 := by
  have hx' := mem_disk.1 hx
  unfold rad
  constructor
  · have : 0 ≤ min (min (x 0) (x 1)) (1 - x 0 - x 1) :=
      le_min (le_min hx'.1 hx'.2.1) (by linarith [hx'.2.2])
    linarith
  · have h1 := min_le_left (min (x 0) (x 1)) (1 - x 0 - x 1)
    have h2 := min_le_right (min (x 0) (x 1)) (1 - x 0 - x 1)
    have h3 := min_le_left (x 0) (x 1)
    have h4 := min_le_right (x 0) (x 1)
    linarith

lemma rad_cone (x : Plane) {s : ℝ} (hs : s ≤ 1) :
    rad ((1 - s) • x + s • ctr) = (1 - s) * rad x + s := by
  have h : 0 ≤ 1 - s := by linarith
  unfold rad ctr
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  rw [show 1 - ((1 - s) * x 0 + s * 3⁻¹) - ((1 - s) * x 1 + s * 3⁻¹) =
    (1 - s) * (1 - x 0 - x 1) + s * 3⁻¹ by ring, min_add_add_right, min_add_add_right,
    ← mul_min_of_nonneg _ _ h, ← mul_min_of_nonneg _ _ h]
  ring

/-- radial projection from the barycentre to the boundary -/
noncomputable def prj (x : Plane) : Plane := (1 - rad x)⁻¹ • (x - rad x • ctr)

lemma cone_prj {x : Plane} (hx : x ∈ disk) : x = (1 - rad x) • prj x + rad x • ctr := by
  unfold prj
  by_cases h : 1 - rad x = 0
  · have h1 : rad x = 1 := by linarith
    have hx' := mem_disk.1 hx
    have h1' := h1
    unfold rad at h1'
    have h1 := min_le_left (min (x 0) (x 1)) (1 - x 0 - x 1)
    have h2 := min_le_right (min (x 0) (x 1)) (1 - x 0 - x 1)
    have h3 := min_le_left (x 0) (x 1)
    have h4 := min_le_right (x 0) (x 1)
    have : x = ctr := by
      ext i; fin_cases i
      · simp [ctr]; linarith
      · simp [ctr]; linarith
    rw [h, zero_smul, zero_add, show rad x = 1 by linarith, one_smul]; exact this
  · rw [smul_inv_smul₀ h]; abel

lemma bd_iff {x : Plane} : x ∈ frontier disk ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1) := by
  rw [mem_bd, mem_disk]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    refine ⟨h1, h2, h3, ?_⟩
    unfold rad at h
    have h' : min (min (x 0) (x 1)) (1 - x 0 - x 1) = 0 := by linarith
    rcases min_choice (min (x 0) (x 1)) (1 - x 0 - x 1) with e | e
    · rcases min_choice (x 0) (x 1) with e' | e'
      · left; rw [← e', ← e, h']
      · right; left; rw [← e', ← e, h']
    · right; right; linarith
  · rintro ⟨h1, h2, h3, h⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    unfold rad
    have h0 : 0 ≤ min (min (x 0) (x 1)) (1 - x 0 - x 1) := le_min (le_min h1 h2) (by linarith)
    have g1 := min_le_left (min (x 0) (x 1)) (1 - x 0 - x 1)
    have g2 := min_le_right (min (x 0) (x 1)) (1 - x 0 - x 1)
    have g3 := min_le_left (x 0) (x 1)
    have g4 := min_le_right (x 0) (x 1)
    rcases h with h | h | h <;> linarith

lemma prj_mem {x : Plane} (hx : x ∈ disk) : prj x ∈ frontier disk := by
  by_cases h : 1 - rad x = 0
  · unfold prj
    rw [h, inv_zero, zero_smul, bd_iff]
    simp
  · have hr := rad_mem hx
    have hpos : 0 < 1 - rad x := lt_of_le_of_ne (by linarith [hr.2]) (Ne.symm h)
    have hx' := mem_disk.1 hx
    have h1 := min_le_left (min (x 0) (x 1)) (1 - x 0 - x 1)
    have h2 := min_le_right (min (x 0) (x 1)) (1 - x 0 - x 1)
    have h3 := min_le_left (x 0) (x 1)
    have h4 := min_le_right (x 0) (x 1)
    have hd : rad x = 3 * min (min (x 0) (x 1)) (1 - x 0 - x 1) := rfl
    have hr0 : rad (prj x) = 0 := by
      have e := rad_cone (prj x) hr.2
      rw [← cone_prj hx] at e
      have : (1 - rad x) * rad (prj x) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h
    refine mem_bd.2 ⟨mem_disk.2 ?_, hr0⟩
    have c0 : prj x 0 = (1 - rad x)⁻¹ * (x 0 - rad x / 3) := by
      simp [prj, ctr]; left; ring
    have c1 : prj x 1 = (1 - rad x)⁻¹ * (x 1 - rad x / 3) := by
      simp [prj, ctr]; left; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [c0]; exact mul_nonneg (inv_nonneg.2 hpos.le) (by linarith)
    · rw [c1]; exact mul_nonneg (inv_nonneg.2 hpos.le) (by linarith)
    · rw [c0, c1, ← mul_add, inv_mul_le_iff₀ hpos]; linarith

lemma cone_mem {p : Plane} (hp : p ∈ frontier disk) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1 - s) • p + s • ctr ∈ disk := by
  have hc : ctr ∈ disk := mem_disk.2 (by simp [ctr]; norm_num)
  exact (convex_convexHull ℝ _ : Convex ℝ disk) (mem_bd.1 hp).1 hc (by linarith [hs.2]) hs.1
    (by ring)

lemma rad_cone' {p : Plane} (hp : p ∈ frontier disk) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    rad ((1 - s) • p + s • ctr) = s := by
  rw [rad_cone p hs.2, (mem_bd.1 hp).2]; ring

lemma prj_cone {p : Plane} (hp : p ∈ frontier disk) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h1 : s ≠ 1) :
    prj ((1 - s) • p + s • ctr) = p := by
  unfold prj
  rw [rad_cone' hp hs, add_sub_cancel_right, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm h1))]

lemma isCompact_disk : IsCompact disk :=
  (Set.toFinite _).isCompact_convexHull ℝ

lemma bd_eq : frontier disk = segment ℝ (0 : Plane) (EuclideanSpace.single 0 1) ∪
    (segment ℝ (0 : Plane) (EuclideanSpace.single 1 1) ∪
      segment ℝ (EuclideanSpace.single 0 1 : Plane) (EuclideanSpace.single 1 1)) := by
  ext x
  rw [bd_iff]
  simp only [mem_union, segment_eq_image', mem_image]
  constructor
  · rintro ⟨h1, h2, h3, h | h | h⟩
    · right; left
      refine ⟨x 1, ⟨h2, by linarith⟩, ?_⟩
      ext i; fin_cases i <;> simp [h]
    · left
      refine ⟨x 0, ⟨h1, by linarith⟩, ?_⟩
      ext i; fin_cases i <;> simp [h]
    · right; right
      refine ⟨x 1, ⟨h2, by linarith⟩, ?_⟩
      ext i; fin_cases i
      · simp; linarith
      · simp
  · rintro (⟨t, ⟨h0, h1⟩, rfl⟩ | ⟨t, ⟨h0, h1⟩, rfl⟩ | ⟨t, ⟨h0, h1⟩, rfl⟩)
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]

/-! ### PL maps on segments have graphs made of segments -/

lemma segU_of_seg {F : Type*} [AddCommGroup F] [Module ℝ F] {f : Plane → F} {u v : Plane}
    {T : Set (Plane × F)} (hT : IsPoly T) (h : T ⊆ (fun x => (x, f x)) '' segment ℝ u v) :
    IsSegU T := by
  induction hT with
  | empty => exact .empty
  | union _ _ h1 h2 =>
    exact (h1 (subset_union_left.trans h)).union (h2 (subset_union_right.trans h))
  | hull P =>
    rcases P.eq_empty_or_nonempty with rfl | hne
    · simpa using IsSegU.empty
    let e : Plane × F →ₗ[ℝ] ℝ := ((innerSL ℝ (v - u)).toLinearMap).comp (LinearMap.fst ℝ Plane F)
    have hinj : ∀ z ∈ convexHull ℝ (P : Set (Plane × F)), ∀ w ∈ convexHull ℝ (P : Set (Plane × F)),
        e z = e w → z = w := by
      intro z hz w hw hzw
      obtain ⟨x, hx, rfl⟩ := h hz
      obtain ⟨y, hy, rfl⟩ := h hw
      rw [segment_eq_image'] at hx hy
      obtain ⟨t, -, rfl⟩ := hx
      obtain ⟨s, -, rfl⟩ := hy
      have : (t - s) * ‖v - u‖ ^ 2 = 0 := by
        simp only [e, LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hzw
        linarith
      have : t • (v - u) = s • (v - u) := by
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h]
        · have : v - u = 0 := by simpa using h
          rw [this, smul_zero, smul_zero]
      simp only [this]
    obtain ⟨p, hp, hpm⟩ := P.exists_min_image e hne
    obtain ⟨q, hq, hqm⟩ := P.exists_max_image e hne
    have hp' := subset_convexHull ℝ (P : Set (Plane × F)) hp
    have hq' := subset_convexHull ℝ (P : Set (Plane × F)) hq
    have hsub : segment ℝ p q ⊆ convexHull ℝ (P : Set (Plane × F)) :=
      (convex_convexHull ℝ _).segment_subset hp' hq'
    have : convexHull ℝ (P : Set (Plane × F)) = segment ℝ p q := by
      refine Subset.antisymm ?_ hsub
      intro z hz
      have h1 : e z ∈ Icc (e p) (e q) := by
        have hc : Convex ℝ (e ⁻¹' Icc (e p) (e q)) := (convex_Icc _ _).linear_preimage e
        have hs : (P : Set (Plane × F)) ⊆ e ⁻¹' Icc (e p) (e q) := fun w hw => ⟨hpm w hw, hqm w hw⟩
        exact convexHull_min hs hc hz
      have h2 := image_segment ℝ e.toAffineMap p q
      simp only [LinearMap.coe_toAffineMap] at h2
      rw [← segment_eq_Icc (h1.1.trans h1.2), ← h2] at h1
      obtain ⟨w, hw, hwz⟩ := h1
      rw [← hinj w (hsub hw) z hz hwz]; exact hw
    rw [this]; exact .seg _ _

/-- The graph of a PL map on the boundary circle is a finite union of segments. -/
lemma segU_bd {F : Type*} [AddCommGroup F] [Module ℝ F] {f : Plane → F}
    (h : PLOn f (frontier disk)) : IsSegU ((fun x => (x, f x)) '' frontier disk) := by
  have m : ∀ u v : Plane, segment ℝ u v ⊆ frontier disk →
      IsSegU ((fun x => (x, f x)) '' segment ℝ u v) := fun u v huv =>
    segU_of_seg (h.mono (.segment u v) huv) le_rfl
  have hs := bd_eq
  have h1 := m 0 (EuclideanSpace.single 0 1) (by rw [hs]; exact subset_union_left)
  have h2 := m 0 (EuclideanSpace.single 1 1)
    (by rw [hs]; exact subset_union_left.trans subset_union_right)
  have h3 := m (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    (by rw [hs]; exact subset_union_right.trans subset_union_right)
  rw [hs, image_union, image_union]
  exact h1.union (h2.union h3)


/-! ### From graphs back to affine pieces -/

section convert
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A function whose graph is convex is the restriction of an affine map. -/
lemma exists_affine {C : Set (E × F)} (hC : Convex ℝ C)
    (hf : ∀ z ∈ C, ∀ w ∈ C, z.1 = w.1 → z.2 = w.2) :
    ∃ a : E →ᵃ[ℝ] F, ∀ z ∈ C, a z.1 = z.2 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨AffineMap.const ℝ E 0, by simp⟩
  let D : Submodule ℝ (E × F) := Submodule.span ℝ ((fun z => z - p) '' C)
  have hD : ∀ w ∈ D, ∃ r : ℝ, 0 ≤ r ∧ ∃ z ∈ C, ∃ z' ∈ C, w = r • (z - z') := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨1, zero_le_one, z, hz, p, hp, by simp⟩
    | zero => exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, z, hz, z', hz', rfl⟩ := hx
      obtain ⟨s, hs, y, hy, y', hy', rfl⟩ := hy
      rcases (add_nonneg hr hs).eq_or_lt with h0 | h0
      · have h1 : r = 0 := by linarith
        have h2 : s = 0 := by linarith
        exact ⟨0, le_rfl, p, hp, p, hp, by simp [h1, h2]⟩
      · refine ⟨r + s, h0.le, _, hC hz hy (a := r / (r + s)) (b := s / (r + s)) (by positivity)
          (by positivity) (by field_simp), _, hC hz' hy' (a := r / (r + s)) (b := s / (r + s))
          (by positivity) (by positivity) (by field_simp), ?_⟩
        have := h0.ne'
        match_scalars <;> field_simp
    | smul c x _ hx =>
      obtain ⟨r, hr, z, hz, z', hz', rfl⟩ := hx
      rcases le_total 0 c with hc | hc
      · exact ⟨c * r, by positivity, z, hz, z', hz', by module⟩
      · exact ⟨-c * r, mul_nonneg (by linarith) hr, z', hz', z, hz, by module⟩
  let φ : D →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp D.subtype
  have hker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h0
    obtain ⟨r, hr, z, hz, z', hz', rfl⟩ := hD w hw
    have h1 : r • (z.1 - z'.1) = 0 := h0
    apply Subtype.ext
    show r • (z - z') = 0
    rcases smul_eq_zero.1 h1 with h | h
    · rw [h, zero_smul]
    · have e1 := sub_eq_zero.1 h
      have e2 := hf z hz z' hz' e1
      rw [Prod.ext e1 e2, sub_self, smul_zero]
  obtain ⟨g, hg⟩ := φ.exists_leftInverse_of_injective hker
  let ψ : E →ₗ[ℝ] F := ((LinearMap.snd ℝ E F).comp D.subtype).comp g
  refine ⟨ψ.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E p.1) +
    AffineMap.const ℝ E p.2, ?_⟩
  intro z hz
  have hzD : z - p ∈ D := Submodule.subset_span ⟨z, hz, rfl⟩
  have h1 : g (z.1 - p.1) = ⟨z - p, hzD⟩ := LinearMap.congr_fun hg ⟨z - p, hzD⟩
  have h2 : ψ (z.1 - p.1) = z.2 - p.2 := by
    show ((g (z.1 - p.1) : D) : E × F).2 = _
    rw [h1]; rfl
  have h3 : ψ (z.1 - p.1) + p.2 = z.2 := by rw [h2]; abel
  simpa using h3

end convert

lemma PiecewiseAffineOn.toPL {s : Set Plane} {f : Plane → Ambient} (h : PiecewiseAffineOn s f) :
    PLOn f s := by
  classical
  obtain ⟨pieces, rfl, hp⟩ := h
  unfold PLOn
  rw [image_iUnion₂]
  have : ∀ t : Finset (Finset Plane), t ⊆ pieces →
      IsPoly (⋃ P ∈ t, (fun x => (x, f x)) '' convexHull ℝ (P : Set Plane)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using IsPoly.empty
    | insert P t _ ih =>
      intro ht
      rw [Finset.set_biUnion_insert]
      refine IsPoly.union ?_ (ih ((Finset.subset_insert _ _).trans ht))
      obtain ⟨a, ha⟩ := hp P (ht (Finset.mem_insert_self _ _))
      exact (PLOn.affine a (IsPoly.hull P)).congr ha.symm
  exact this pieces le_rfl

lemma PLOn.toPA {s : Set Plane} {f : Plane → Ambient} (h : PLOn f s) : PiecewiseAffineOn s f := by
  classical
  have key : ∀ T : Set (Plane × Ambient), IsPoly T → (∀ z ∈ T, f z.1 = z.2) →
      ∃ pieces : Finset (Finset Plane), Prod.fst '' T = (⋃ P ∈ pieces, convexHull ℝ (P : Set Plane)) ∧
        ∀ P ∈ pieces, ∃ a : Plane →ᵃ[ℝ] Ambient, EqOn f a (convexHull ℝ (P : Set Plane)) := by
    intro T hT
    induction hT with
    | empty => intro _; exact ⟨∅, by simp, by simp⟩
    | union _ _ h1 h2 =>
      intro h
      obtain ⟨p1, a1, b1⟩ := h1 fun z hz => h z (Or.inl hz)
      obtain ⟨p2, a2, b2⟩ := h2 fun z hz => h z (Or.inr hz)
      refine ⟨p1 ∪ p2, ?_, ?_⟩
      · rw [image_union, a1, a2, Finset.set_biUnion_union]
      · intro P hP
        rcases Finset.mem_union.1 hP with h | h
        · exact b1 P h
        · exact b2 P h
    | hull P =>
      intro h
      obtain ⟨a, ha⟩ := exists_affine (convex_convexHull ℝ (P : Set (Plane × Ambient)))
        (fun z hz w hw e => by rw [← h z hz, ← h w hw, e])
      have e : Prod.fst '' convexHull ℝ (P : Set (Plane × Ambient)) =
          convexHull ℝ ((P.image Prod.fst : Finset Plane) : Set Plane) := by
        have := (LinearMap.fst ℝ Plane Ambient).image_convexHull (P : Set (Plane × Ambient))
        simpa using this
      refine ⟨{P.image Prod.fst}, by rw [e]; simp, ?_⟩
      intro Q hQ
      rw [Finset.mem_singleton] at hQ
      subst hQ
      refine ⟨a, ?_⟩
      rw [← e]
      rintro _ ⟨z, hz, rfl⟩
      rw [h z hz, ha z hz]
  obtain ⟨pieces, h1, h2⟩ := key _ h (by rintro _ ⟨x, _, rfl⟩; rfl)
  refine ⟨pieces, ?_, h2⟩
  rw [← h1, image_image]; simp


/-- Small pushes along `d` are PL homeomorphisms preserving `U`. -/
theorem shear {l : Ambient → ℝ} (hl : PLG l) {U : Set Ambient} (hlU : ∀ x ∉ U, l x = 0)
    (d : Ambient) : ∃ ε > 0, ∀ s : ℝ, |s| < ε → ∃ ψ : Ambient → Ambient,
      (∀ x, ψ (x + (s * l x) • d) = x) ∧ (∀ y, ψ y + (s * l (ψ y)) • d = y) ∧
      MapsTo (fun x => x + (s * l x) • d) U U ∧ MapsTo ψ U U ∧
      (∀ S, IsPoly S → PLOn (fun x => x + (s * l x) • d) S) ∧ ∀ S, IsPoly S → PLOn ψ S := by
  obtain ⟨L, hL⟩ := hl.lip
  have hLd : 0 ≤ (L : ℝ) * ‖d‖ := by positivity
  refine ⟨((L : ℝ) * ‖d‖ + 1)⁻¹, by positivity, fun s hs => ?_⟩
  set q : ℝ := |s| * (L * ‖d‖) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0:ℝ) < L * ‖d‖ + 1)).1
      (by rwa [one_div] : |s| < 1 / (L * ‖d‖ + 1))
    have h2 := abs_nonneg s
    rw [hq]; linarith
  -- the basic estimate
  have est : ∀ x y : Ambient, ‖(s * l x) • d - (s * l y) • d‖ ≤ q * ‖x - y‖ := by
    intro x y
    rw [← sub_smul, ← mul_sub, norm_smul, norm_mul, Real.norm_eq_abs]
    have := hL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    calc |s| * ‖l x - l y‖ * ‖d‖ ≤ |s| * (L * ‖x - y‖) * ‖d‖ := by gcongr
      _ = q * ‖x - y‖ := by rw [hq]; ring
  have hcon : ∀ y : Ambient, ContractingWith (Real.toNNReal q) (fun x => y - (s * l x) • d) := by
    intro y
    refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal q hq0]; exact hq1, ?_⟩
    refine LipschitzWith.of_dist_le' fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    exact est a b
  let ψ : Ambient → Ambient := fun y => (hcon y).fixedPoint
  have h2 : ∀ y, ψ y + (s * l (ψ y)) • d = y := by
    intro y
    have : y - (s * l (ψ y)) • d = ψ y := (hcon y).fixedPoint_isFixedPt
    nth_rewrite 1 [← this]; abel
  have h1 : ∀ x, ψ (x + (s * l x) • d) = x := by
    intro x
    refine ((hcon _).fixedPoint_unique ?_).symm
    show x + (s * l x) • d - (s * l x) • d = x
    abel
  have hφU : MapsTo (fun x => x + (s * l x) • d) U U := by
    intro x hx
    by_contra h
    have h0 : l (x + (s * l x) • d) = 0 := hlU _ h
    have e := est x (x + (s * l x) • d)
    rw [h0, mul_zero, zero_smul, sub_zero, sub_add_cancel_left, norm_neg] at e
    have hz : ‖(s * l x) • d‖ = 0 := by
      have := norm_nonneg ((s * l x) • d)
      nlinarith
    rw [norm_eq_zero] at hz
    simp only [hz, add_zero] at h
    exact h hx
  have hψU : MapsTo ψ U U := by
    intro y hy
    by_contra h
    have e := h2 y
    rw [hlU _ h, mul_zero, zero_smul, add_zero] at e
    exact h (e.symm ▸ hy)
  have hφ : ∀ S, IsPoly S → PLOn (fun x => x + (s * l x) • d) S := fun S hS =>
    (PLOn.affine (AffineMap.id ℝ Ambient) hS).add (((hl.pl S hS).const_mul s).smul_const d)
  refine ⟨ψ, h1, h2, hφU, hψU, hφ, ?_⟩
  intro S hS
  have hψc : Continuous ψ := by
    refine (LipschitzWith.of_dist_le' (K := (1 - q)⁻¹) fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, le_inv_mul_iff₀ (by linarith)]
    have e := est (ψ a) (ψ b)
    have : a - b = (ψ a - ψ b) + ((s * l (ψ a)) • d - (s * l (ψ b)) • d) := by
      nth_rewrite 1 [← h2 a, ← h2 b]; abel
    have h3 : ‖ψ a - ψ b‖ ≤ ‖a - b‖ + ‖(s * l (ψ a)) • d - (s * l (ψ b)) • d‖ := by
      rw [this]
      simpa using norm_sub_le ((ψ a - ψ b) + ((s * l (ψ a)) • d - (s * l (ψ b)) • d))
        ((s * l (ψ a)) • d - (s * l (ψ b)) • d)
    linarith
  obtain ⟨Q, hQ, hSQ⟩ := exists_poly_superset (hS.isCompact.image hψc)
  refine (PLOn.inv (hφ Q hQ) (g := ψ) fun x _ => h1 x).mono hS ?_
  intro y hy
  exact ⟨ψ y, hSQ ⟨y, hy, rfl⟩, h2 y⟩

/-- Fillability is locally constant along a one-parameter push. -/
theorem fill_local {U : Set Ambient} (hU : IsOpen U) {f : Plane → Ambient} {β : Plane → ℝ}
    (hf : PLOn f (frontier disk)) (hβ : PLOn β (frontier disk)) (hinj : InjOn f (frontier disk))
    (hfU : MapsTo f (frontier disk) U) (d : Ambient) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → (Fill U (fun p => f p + (s * β p) • d) ↔ Fill U f) := by
  set C := frontier disk
  let g := Function.invFunOn f C
  have hg : ∀ p ∈ C, g (f p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hseg : IsSegU ((fun x => (x, β (g x))) '' (f '' C)) := by
    have := (segU_bd (hf.pair hβ)).image (LinearMap.snd ℝ Plane (Ambient × ℝ))
    convert this using 1
    rw [image_image, image_image]
    exact image_congr fun p hp => by simp [hg p hp]
  obtain ⟨l, hl, hlK, hlU⟩ := extend hU (mapsTo_iff_image_subset.1 hfU) hseg
  obtain ⟨ε, hε, hsh⟩ := shear hl hlU d
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := hsh s hs
  have hfl : ∀ p ∈ C, l (f p) = β p := fun p hp => by
    have : l (f p) = β (g (f p)) := hlK ⟨p, hp, rfl⟩
    rw [this, hg p hp]
  constructor
  · rintro ⟨F, a1, a2, a3, a4⟩
    refine ⟨fun x => ψ (F x), a1.comp (h6 _ a1.img) (mapsTo_image _ _), ?_, h4.comp a3, ?_⟩
    · intro x hx y hy hxy
      apply a2 hx hy
      have : ψ (F x) = ψ (F y) := hxy
      rw [← h2 (F x), ← h2 (F y), this]
    · intro p hp
      show ψ (F p) = f p
      rw [a4 hp]
      show ψ (f p + (s * β p) • d) = f p
      rw [← hfl p hp]; exact h1 _
  · rintro ⟨F, a1, a2, a3, a4⟩
    refine ⟨fun x => F x + (s * l (F x)) • d, a1.comp (h5 _ a1.img) (mapsTo_image _ _), ?_,
      h3.comp a3, ?_⟩
    · intro x hx y hy hxy
      apply a2 hx hy
      have : F x + (s * l (F x)) • d = F y + (s * l (F y)) • d := hxy
      rw [← h1 (F x), ← h1 (F y), this]
    · intro p hp
      show F p + (s * l (F p)) • d = f p + (s * β p) • d
      rw [a4 hp, hfl p hp]

/-- The move lemma: an embedded linear push transports fillings. -/
theorem fill_move {U : Set Ambient} (hU : IsOpen U) {f : Plane → Ambient} {β : Plane → ℝ}
    (hf : PLOn f (frontier disk)) (hβ : PLOn β (frontier disk)) (d : Ambient)
    (hinj : ∀ t ∈ Icc (0:ℝ) 1, InjOn (fun p => f p + (t * β p) • d) (frontier disk))
    (hfU : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (fun p => f p + (t * β p) • d) (frontier disk) U)
    (h : Fill U (fun p => f p + β p • d)) : Fill U f := by
  let P : Icc (0:ℝ) 1 → Prop := fun t => Fill U (fun p => f p + (t.1 * β p) • d)
  have hP : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t, ht⟩
    have hft : PLOn (fun p => f p + (t * β p) • d) (frontier disk) :=
      hf.add ((hβ.const_mul t).smul_const d)
    obtain ⟨ε, hε, he⟩ := fill_local hU hft hβ (hinj t ht) (hfU t ht) d
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, ?_⟩
    rintro ⟨r, hr⟩ hrt
    have := he (r - t) hrt
    refine propext (Iff.trans (Eq.to_iff ?_) this)
    show Fill U _ = Fill U _
    congr 1
    funext p
    module
  have e := hP.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩
  have h1 : P ⟨1, by simp⟩ := by simpa [P] using h
  rw [← e] at h1
  simpa [P] using h1


/-- A PL embedded circle near a point `v` of `U` is filled by a cone. -/
theorem fill_cone {U : Set Ambient} {v : Ambient} {r : ℝ} (hr : 0 < r)
    (hv : Metric.ball v r ⊆ U) {f : Plane → Ambient}
    (hf : PLOn f (frontier disk)) (hinj : InjOn f (frontier disk))
    (hfv : ∀ p ∈ frontier disk, ‖f p - v‖ < r) : Fill U f := by
  have hK : IsSegU (f '' frontier disk) := by
    have := (segU_bd hf).image (LinearMap.snd ℝ Plane Ambient)
    rw [image_image] at this
    simpa using this
  obtain ⟨z, hz, hgen⟩ := exists_pt hK v hr
  let F : Plane → Ambient := fun x => (1 - rad x) • f (prj x) + rad x • z
  have hFc : ∀ p ∈ frontier disk, ∀ s ∈ Icc (0:ℝ) 1,
      F ((1 - s) • p + s • ctr) = (1 - s) • f p + s • z := by
    intro p hp s hs
    simp only [F, rad_cone' hp hs]
    by_cases h1 : s = 1
    · simp [h1]
    · rw [prj_cone hp hs h1]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have := IsPoly.cone hf (ctr, z)
    unfold PLOn
    convert this using 1
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨prj x, prj_mem hx, rfl⟩, rad x, rad_mem hx, ?_⟩
      exact Prod.ext (cone_prj hx) rfl
    · rintro ⟨_, ⟨p, hp, rfl⟩, s, hs, rfl⟩
      refine ⟨(1 - s) • p + s • ctr, cone_mem hp hs, ?_⟩
      exact Prod.ext rfl (hFc p hp s hs)
  · intro x hx y hy hxy
    have hp := prj_mem hx
    have hq := prj_mem hy
    have hs := rad_mem hx
    have ht := rad_mem hy
    have hx' := cone_prj hx
    have hy' := cone_prj hy
    have hxy' : (1 - rad x) • f (prj x) + rad x • z = (1 - rad y) • f (prj y) + rad y • z := hxy
    generalize prj x = p at *
    generalize prj y = q at *
    generalize rad x = s at *
    generalize rad y = t at *
    by_cases hst : s = t
    · subst hst
      by_cases h1 : s = 1
      · rw [hx', hy', h1]; simp
      · have h2 := add_right_cancel hxy'
        have h3 : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        have h4 := smul_right_injective Ambient h3 h2
        rw [hx', hy', hinj hp hq h4]
    · exfalso
      have h3 : s - t ≠ 0 := sub_ne_zero.2 hst
      refine hgen (f p) ⟨p, hp, rfl⟩ (f q) ⟨q, hq, rfl⟩ ((1 - t) / (s - t)) ?_
      have h4 : (s - t) • z = (1 - t) • f q - (1 - s) • f p := by
        have : s • z - t • z = (1 - t) • f q - (1 - s) • f p := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm (s • z), hxy']
        rw [sub_smul, this]
      apply smul_right_injective Ambient h3
      show (s - t) • z = (s - t) • (f p + ((1 - t) / (s - t)) • (f q - f p))
      rw [h4, smul_add, smul_smul, mul_div_cancel₀ _ h3]
      module
  · intro x hx
    apply hv
    have hs := rad_mem hx
    exact (convex_ball v r) (by simpa [dist_eq_norm] using hfv _ (prj_mem hx))
      (by simpa [dist_eq_norm] using hz) (by linarith [hs.2]) hs.1 (by ring)
  · intro p hp
    have := hFc p hp 0 (by simp)
    simpa using this


/-- Many moves in a row, with generic directions close to prescribed ones. -/
theorem fill_moves {U : Set Ambient} (hU : IsOpen U) {f : Plane → Ambient}
    (hf : PLOn f (frontier disk)) (hinj : InjOn f (frontier disk)) {R δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p ∈ frontier disk, ∀ y, ‖y‖ ≤ R → f p + y ∈ U)
    (β : Plane → Plane → ℝ) (v : Plane → Ambient) (s : Finset Plane)
    (hβ : ∀ c ∈ s, PLOn (β c) (frontier disk)) (hβ0 : ∀ c ∈ s, ∀ p, 0 ≤ β c p)
    (hβ1 : ∀ p ∈ frontier disk, ∑ c ∈ s, β c p ≤ 1) (hv : ∀ c ∈ s, ‖v c‖ + δ ≤ R) :
    ∃ d : Plane → Ambient, (∀ c ∈ s, ‖d c - v c‖ < δ) ∧
      PLOn (fun p => f p + ∑ c ∈ s, β c p • d c) (frontier disk) ∧
      InjOn (fun p => f p + ∑ c ∈ s, β c p • d c) (frontier disk) ∧
      (Fill U (fun p => f p + ∑ c ∈ s, β c p • d c) → Fill U f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v, by simp, by simpa using hf, by simpa using hinj, by simp⟩
  | insert a t ha ih =>
    have hsum : ∀ p ∈ frontier disk, β a p + ∑ c ∈ t, β c p ≤ 1 := fun p hp => by
      have := hβ1 p hp
      rwa [Finset.sum_insert ha] at this
    have ha0 : ∀ p, 0 ≤ β a p := hβ0 a (Finset.mem_insert_self _ _)
    obtain ⟨d, g1, g2, g3, g4⟩ := ih (fun c hc => hβ c (Finset.mem_insert_of_mem hc))
      (fun c hc => hβ0 c (Finset.mem_insert_of_mem hc))
      (fun p hp => by linarith [hsum p hp, ha0 p])
      (fun c hc => hv c (Finset.mem_insert_of_mem hc))
    set f1 : Plane → Ambient := fun p => f p + ∑ c ∈ t, β c p • d c with hf1
    have hK : IsSegU (f1 '' frontier disk) := by
      have := (segU_bd g2).image (LinearMap.snd ℝ Plane Ambient)
      rw [image_image] at this
      simpa using this
    obtain ⟨e, he, hgen⟩ := exists_dir hK (v a) hδ
    have hβa := hβ a (Finset.mem_insert_self _ _)
    have hinj' : ∀ r : ℝ, InjOn (fun p => f1 p + (r * β a p) • e) (frontier disk) := by
      intro r p hp q hq hpq
      have hpq' : f1 p + (r * β a p) • e = f1 q + (r * β a q) • e := hpq
      have h1 : (r * β a q - r * β a p) • e = f1 p - f1 q := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, ← hpq', add_comm]
      by_cases h0 : r * β a q - r * β a p = 0
      · rw [h0, zero_smul] at h1
        exact g3 hp hq (sub_eq_zero.1 h1.symm)
      · exfalso
        refine hgen _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ (r * β a q - r * β a p)⁻¹ ?_
        rw [← h1, inv_smul_smul₀ h0]
    have hnorm : ∀ {x w : Ambient}, ‖x - w‖ < δ → ‖w‖ + δ ≤ R → ‖x‖ ≤ R := by
      intro x w h1 h2
      have := norm_add_le (x - w) w
      rw [sub_add_cancel] at this
      linarith
    have heR : ‖e‖ ≤ R := hnorm he (hv a (Finset.mem_insert_self _ _))
    have hR : 0 ≤ R := (norm_nonneg _).trans heR
    have hU' : ∀ r ∈ Icc (0:ℝ) 1, MapsTo (fun p => f1 p + (r * β a p) • e) (frontier disk) U := by
      intro r hr p hp
      show f p + ∑ c ∈ t, β c p • d c + (r * β a p) • e ∈ U
      rw [add_assoc]
      apply hball p hp
      have h1 : ‖∑ c ∈ t, β c p • d c‖ ≤ (∑ c ∈ t, β c p) * R := by
        rw [Finset.sum_mul]
        refine norm_sum_le_of_le _ fun c hc => ?_
        have hc0 := hβ0 c (Finset.mem_insert_of_mem hc) p
        rw [norm_smul, Real.norm_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left
          (hnorm (g1 c hc) (hv c (Finset.mem_insert_of_mem hc))) hc0
      have h2 : ‖(r * β a p) • e‖ ≤ β a p * R := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 (ha0 p))]
        exact mul_le_mul (mul_le_of_le_one_left (ha0 p) hr.2) heR (norm_nonneg _) (ha0 p)
      have h3 := mul_le_mul_of_nonneg_right (hsum p hp) hR
      have h4 := norm_add_le (∑ c ∈ t, β c p • d c) ((r * β a p) • e)
      linarith
    have hfun : (fun p => f p + ∑ c ∈ insert a t, β c p • (Function.update d a e) c) =
        fun p => f1 p + β a p • e := by
      funext p
      rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl (fun c hc => by
        rw [Function.update_of_ne (fun h => ha (h ▸ hc) : c ≠ a)])]
      simp only [hf1]; abel
    refine ⟨Function.update d a e, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [Function.update_self]; exact he
      · rw [Function.update_of_ne (fun h => ha (h ▸ hc) : c ≠ a)]; exact g1 c hc
    · rw [hfun]; exact g2.add (hβa.smul_const e)
    · rw [hfun]; simpa using hinj' 1
    · rw [hfun]; exact fun h => g4 (fill_move hU g2 hβa e (fun r _ => hinj' r) hU' h)

/-- Weighted averages stay close. -/
lemma avg_close {s : Finset Plane} {w : Plane → ℝ} (h0 : ∀ c ∈ s, 0 ≤ w c)
    (h1 : ∑ c ∈ s, w c = 1) {x : Ambient} {u : Plane → Ambient} {ε : ℝ}
    (h : ∀ c ∈ s, w c ≠ 0 → ‖x - u c‖ ≤ ε) : ‖x - ∑ c ∈ s, w c • u c‖ ≤ ε := by
  have e : x - ∑ c ∈ s, w c • u c = ∑ c ∈ s, w c • (x - u c) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
  rw [e]
  have : ‖∑ c ∈ s, w c • (x - u c)‖ ≤ ∑ c ∈ s, w c * ε := by
    refine norm_sum_le_of_le _ fun c hc => ?_
    rw [norm_smul, Real.norm_of_nonneg (h0 c hc)]
    by_cases hz : w c = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (h c hc hz) (h0 c hc)
  rwa [← Finset.sum_mul, h1, one_mul] at this

theorem fill_of_homotopy {U : Set Ambient} (hU : IsOpen U) {γ : Plane → Ambient}
    (hγ : PLOn γ (frontier disk)) (hinj : InjOn γ (frontier disk)) {h : Plane → Ambient}
    (hc : ContinuousOn h disk) (hhU : MapsTo h disk U) (hhγ : EqOn h γ (frontier disk)) :
    Fill U γ := by
  have hbd : frontier disk ⊆ disk := fun p hp => (mem_bd.1 hp).1
  have hbdc : IsCompact (frontier disk) :=
    isCompact_disk.of_isClosed_subset isClosed_frontier hbd
  obtain ⟨ρ, hρ, hρU⟩ := (isCompact_disk.image_of_continuousOn hc).exists_thickening_subset_open hU
    (mapsTo_iff_image_subset.1 hhU)
  obtain ⟨ε, hε, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ 6 * ε < ρ := ⟨ρ / 7, by linarith, by linarith⟩
  have near : ∀ x ∈ disk, ∀ y, ‖y - h x‖ < ρ → y ∈ U := fun x hx y hy =>
    hρU (Metric.mem_thickening_iff.2 ⟨h x, ⟨x, hx, rfl⟩, by rwa [dist_eq_norm]⟩)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_disk.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨s, β, b1, b2, b3, b4, b5⟩ := exists_partition hbdc hη
  obtain ⟨M, hM⟩ := isCompact_disk.isBounded.exists_norm_le
  have hctr : ctr ∈ disk := mem_disk.2 (by simp [ctr]; norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * M / η))
  have hN1 : (1:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN0 : (0:ℝ) < N := by linarith
  have hNM : 2 * M / N < η := by
    have := (le_max_right _ _).trans_lt hN
    rw [div_lt_iff₀ hη] at this
    rw [div_lt_iff₀ hN0]; linarith
  -- the homotopy `H`, and for each time `r` an approximation `g r` of it that is PL in the boundary variable
  let H : Plane → ℝ → Ambient := fun p r => h ((1 - r) • p + r • ctr)
  let g : ℝ → Plane → Ambient := fun r p => ∑ c ∈ s, β c p • H c r
  have hg : ∀ r ∈ Icc (0:ℝ) 1, ∀ p ∈ frontier disk, ‖H p r - g r p‖ ≤ ε := by
    intro r hr p hp
    refine avg_close (fun c hc => b3 c hc p) (b4 p hp) fun c hc hne => ?_
    rw [← dist_eq_norm]
    refine (huc _ (cone_mem hp hr) _ (cone_mem (b1 c hc) hr) ?_).le
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by linarith [hr.2])]
    have h1 := b5 c hc p hne
    rw [dist_eq_norm] at h1
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])).trans_lt h1
  have hH : ∀ p ∈ frontier disk, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, r' - r = 1 / N →
      ‖H p r' - H p r‖ ≤ ε := by
    intro p hp r hr r' hr' hrr
    rw [← dist_eq_norm]
    refine (huc _ (cone_mem hp hr') _ (cone_mem hp hr) ?_).le
    rw [dist_eq_norm, show (1 - r') • p + r' • ctr - ((1 - r) • p + r • ctr) =
      (r' - r) • (ctr - p) by module, hrr, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := hM p (hbd hp)
    have h2 := hM _ hctr
    have h3 := norm_sub_le ctr p
    calc 1 / (N:ℝ) * ‖ctr - p‖ ≤ 1 / N * (2 * M) := by gcongr; linarith
      _ = 2 * M / N := by ring
      _ < η := hNM
  have key : ∀ j : ℕ, j ≤ N → ∀ f : Plane → Ambient, PLOn f (frontier disk) →
      InjOn f (frontier disk) →
      (∀ p ∈ frontier disk, ‖f p - g (1 - j / N) p‖ < ε * (3 - j / N)) → Fill U f := by
    intro j
    induction j with
    | zero =>
      intro _ f hf hfi hfg
      refine fill_cone (v := h ctr) (r := 3 * ε) (by linarith) ?_ hf hfi ?_
      · intro y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact near ctr hctr y (by linarith)
      · intro p hp
        have h1 := hfg p hp
        have h2 : g (1 - (0:ℕ) / N) p = h ctr := by
          simp [g, H, ← Finset.sum_smul, b4 p hp]
        rw [h2] at h1
        simpa [mul_comm] using h1
    | succ j ih =>
      intro hj f hf hfi hfg
      have hj' : ((j:ℝ) + 1) ≤ N := by exact_mod_cast hj
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      push_cast at hfg
      set r : ℝ := 1 - (j + 1) / N with hr
      set r' : ℝ := 1 - j / N with hr'
      have hrr : r' - r = 1 / N := by rw [hr, hr']; ring
      have q1 : ((j:ℝ) + 1) / N ≤ 1 := by rwa [div_le_one hN0]
      have q2 : 0 ≤ (j:ℝ) / N := by positivity
      have q3 : 0 < 1 / (N:ℝ) := by positivity
      have q4 : ((j:ℝ) + 1) / N = j / N + 1 / N := by ring
      have q5 : 1 / (N:ℝ) < 1 := by rw [div_lt_one hN0]; exact hN1
      have hrI : r ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have hrI' : r' ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have hδ : 0 < ε * (1 / N) := mul_pos hε q3
      have hδε : ε * (1 / N) ≤ ε := mul_le_of_le_one_right hε.le q5.le
      obtain ⟨d, d1, d2, d3, d4⟩ := fill_moves hU hf hfi (R := 2 * ε) hδ (fun p hp y hy => by
          have e1 := hfg p hp
          have e2 := hg r hrI p hp
          refine near _ (cone_mem hp hrI) _ ?_
          show ‖f p + y - H p r‖ < ρ
          rw [show f p + y - H p r = (f p - g r p) - (H p r - g r p) + y by abel]
          have e3 := norm_add_le ((f p - g r p) - (H p r - g r p)) y
          have e4 := norm_sub_le (f p - g r p) (H p r - g r p)
          have e5 : ε * (3 - ((j:ℝ) + 1) / N) ≤ ε * 3 :=
            mul_le_mul_of_nonneg_left (by linarith) hε.le
          linarith)
        β (fun c => H c r' - H c r) s (fun c hc => (b2 c hc).pl _ hf.dom) b3
        (fun p hp => (b4 p hp).le)
        (fun c hc => by have := hH c (b1 c hc) r hrI r' hrI' hrr; linarith)
      refine d4 (ih (by omega) _ d2 d3 fun p hp => ?_)
      have e1 := hfg p hp
      have e2 : f p + ∑ c ∈ s, β c p • d c - g r' p =
          (f p - g r p) + ∑ c ∈ s, β c p • (d c - (H c r' - H c r)) := by
        simp only [g, smul_sub, Finset.sum_sub_distrib]; abel
      have e3 : ‖∑ c ∈ s, β c p • (d c - (H c r' - H c r))‖ ≤ ε * (1 / N) := by
        have : ‖∑ c ∈ s, β c p • (d c - (H c r' - H c r))‖ ≤ ∑ c ∈ s, β c p * (ε * (1 / N)) := by
          refine norm_sum_le_of_le _ fun c hc => ?_
          rw [norm_smul, Real.norm_of_nonneg (b3 c hc p)]
          exact mul_le_mul_of_nonneg_left (d1 c hc).le (b3 c hc p)
        rwa [← Finset.sum_mul, b4 p hp, one_mul] at this
      rw [e2]
      have e4 := norm_add_le (f p - g r p) (∑ c ∈ s, β c p • (d c - (H c r' - H c r)))
      have e5 : ε * (3 - (j:ℝ) / N) = ε * (3 - ((j:ℝ) + 1) / N) + ε * (1 / N) := by ring
      linarith
  refine key N le_rfl γ hγ hinj fun p hp => ?_
  rw [div_self hN0.ne', sub_self]
  have h1 := hg 0 (by simp) p hp
  have h2 : H p 0 = γ p := by simp [H, hhγ hp]
  rw [h2] at h1
  linarith

theorem solution_main :
    ∀ U : Set Ambient, IsOpen U → ∀ γ : Plane → Ambient,
      PiecewiseAffineOn (frontier disk) γ → InjOn γ (frontier disk) →
      (∃ h : Plane → Ambient, ContinuousOn h disk ∧ MapsTo h disk U ∧ EqOn h γ (frontier disk)) →
      ∃ F : Plane → Ambient, PiecewiseAffineOn disk F ∧ InjOn F disk ∧
        MapsTo F disk U ∧ EqOn F γ (frontier disk) := by
  rintro U hU γ hγ hinj ⟨h, hc, hhU, hhγ⟩
  obtain ⟨F, h1, h2, h3, h4⟩ := fill_of_homotopy hU (PiecewiseAffineOn.toPL hγ) hinj hc hhU hhγ
  exact ⟨F, h1.toPA, h2, h3, h4⟩

end OMA.P_mo_458290

theorem OMA.solution : type_of% @OMA.S_mo_458290.main :=
  OMA.P_mo_458290.solution_main
