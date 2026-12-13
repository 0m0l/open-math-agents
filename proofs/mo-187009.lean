import OMAStatements.S_mo_187009

/-!
# Counting ends of a regular fiber

Source: https://mathoverflow.net/questions/187009
The signed cancellation argument is due to Pietro Majer,
https://mathoverflow.net/a/187022 (CC BY-SA).

We give a direct proof of the oriented boundary count. Cover a compact
union of path components by finitely many closed coordinate arcs.
Cut these arcs at the finite set of chart endpoints and the given
incoming boundary points. Following the next positive arc gives an
injection from cuts other than outgoing boundary points into cuts
other than incoming boundary points. Two arcs ending at the same
point overlap immediately before it by orientation, and have the
same starting cut by connectedness.

The inverse function theorem produces the needed charts. Cramer's
rule checks compatibility of their orientations and the signs at
the sphere. The union of components starting at unsuccessful boundary
hits is compact because any limit point outside the fiber must be a
zero. Apply the count in both orientations.
-/

namespace OMA.S_mo_187009

open Set Filter Metric
open scoped Topology

variable {n : ℕ}

section Arcs

variable {E : Type} [MetricSpace E] {X : Set E}
  {O : E → (E → ℝ) → Prop}

/-- A closed subarc in a regular fiber. Its coordinate increases in the
positive direction of every compatible chart at each point. -/
private structure Arc (X : Set E) (O : E → (E → ℝ) → Prop) where
  a : ℝ
  b : ℝ
  lt : a < b
  f : ℝ → E
  g : E → ℝ
  cf : ∀ t ∈ Icc a b, ContinuousAt f t
  cg : Continuous g
  mem : ∀ t ∈ Icc a b, f t ∈ X
  left : ∀ t ∈ Icc a b, g (f t) = t
  localInv : ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝 (f t), x ∈ X → f (g x) = x
  pos : ∀ t ∈ Icc a b, O (f t) g
  lower : ∀ t ∈ Icc a b, ∀ h, O (f t) h → ∀ᶠ s in 𝓝[<] t, h (f s) < h (f t)

namespace Arc

variable (A : Arc X O)

private def full : Set E := A.f '' Icc A.a A.b
private def core : Set E := A.f '' Ioo A.a A.b

private lemma full_sub : A.full ⊆ X := image_subset_iff.mpr A.mem
private lemma core_sub : A.core ⊆ A.full := image_mono Ioo_subset_Icc_self

private lemma full_closed : IsClosed A.full :=
  (isCompact_Icc.image_of_continuousOn (fun t ht => (A.cf t ht).continuousWithinAt)).isClosed

private lemma ends_ne : A.f A.a ≠ A.f A.b := by
  intro he
  have h := congrArg A.g he
  rw [A.left _ (left_mem_Icc.mpr A.lt.le), A.left _ (right_mem_Icc.mpr A.lt.le)] at h
  exact A.lt.ne h

private lemma joined {x y : E} (hx : x ∈ A.full) (hy : y ∈ A.full) : JoinedIn X x y := by
  have h : IsPathConnected A.full :=
    ((convex_Icc A.a A.b).isPathConnected (nonempty_Icc.mpr A.lt.le)).image'
      (fun t ht => (A.cf t ht).continuousWithinAt)
  exact (h.joinedIn x hx y hy).mono A.full_sub

private lemma cover {x : E} (hx : x ∈ A.core) :
    x ∈ interior {z | z ∈ X → z ∈ A.full} := by
  obtain ⟨t,ht,rfl⟩ := hx
  have ht' := Ioo_subset_Icc_self ht
  rw [mem_interior_iff_mem_nhds]
  have he : ∀ᶠ z in 𝓝 (A.f t), A.g z ∈ Ioo A.a A.b :=
    A.cg.continuousAt (isOpen_Ioo.mem_nhds (by rwa [A.left t ht']))
  filter_upwards [A.localInv t ht', he] with z hz hg h
  exact ⟨A.g z, Ioo_subset_Icc_self hg, hz h⟩

private lemma overlap (B : Arc X O) (h : A.f A.b = B.f B.b) :
    (A.core ∩ B.full).Nonempty := by
  have ha := right_mem_Icc.mpr A.lt.le
  have hb := right_mem_Icc.mpr B.lt.le
  have ho : O (A.f A.b) B.g := h.symm ▸ B.pos B.b hb
  have hg := A.lower _ ha B.g ho
  have he : B.g (A.f A.b) = B.b := h ▸ B.left B.b hb
  rw [he] at hg
  have hlow : ∀ᶠ s in 𝓝[<] A.b, B.a < B.g (A.f s) :=
    ((B.cg.continuousAt.comp (A.cf _ ha)).tendsto.mono_left nhdsWithin_le_nhds)
      (lt_mem_nhds (show B.a < B.g (A.f A.b) by rw [he]; exact B.lt))
  have hI : ∀ᶠ z in 𝓝 (A.f A.b), z ∈ X → B.f (B.g z) = z := h.symm ▸ B.localInv _ hb
  have hi := ((A.cf _ ha).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio A.b))).eventually hI
  have hm : ∀ᶠ s in 𝓝[<] A.b, s ∈ Ioo A.a A.b := Ioo_mem_nhdsLT A.lt
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (hm.and (hg.and (hlow.and hi))).exists
  exact ⟨A.f s, ⟨s,hs,rfl⟩, B.g (A.f s), ⟨h₂.le,h₁.le⟩,
    h₃ (A.mem s (Ioo_subset_Icc_self hs))⟩

private lemma trichotomy {x : E} (hx : x ∈ A.full) :
    x = A.f A.a ∨ x = A.f A.b ∨ x ∈ A.core := by
  obtain ⟨t,ht,rfl⟩ := hx
  rcases ht.1.eq_or_lt with h|h
  · exact Or.inl (congrArg A.f h.symm)
  rcases ht.2.eq_or_lt with h'|h'
  · exact Or.inr (Or.inl (congrArg A.f h'))
  exact Or.inr (Or.inr ⟨t, ⟨h,h'⟩, rfl⟩)

/-- Two arcs between consecutive cuts cannot have the same right end
unless they also have the same left end. -/
private lemma incoming (B : Arc X O) (h : A.f A.b = B.f B.b)
    {V : Set E} (ha : A.f A.a ∈ V) (hb : B.f B.a ∈ V) (hc : B.f B.b ∈ V)
    (hA : ∀ x ∈ A.core, x ∉ V) (hB : ∀ x ∈ B.core, x ∉ V) :
    A.f A.a = B.f B.a := by
  let U := interior {z | z ∈ X → z ∈ B.full}
  have H (x) (hx : x ∈ A.core) (he : x ∈ B.full) : x ∈ U := by
    rcases B.trichotomy he with h|h|h
    · exact (hA x hx (h.symm ▸ hb)).elim
    · exact (hA x hx (h.symm ▸ hc)).elim
    exact B.cover h
  have hsub : A.core ⊆ B.full := by
    intro x hx
    by_contra hn
    have hs : IsPreconnected A.core := isPreconnected_Ioo.image A.f
      fun s hs => (A.cf s (Ioo_subset_Icc_self hs)).continuousWithinAt
    obtain ⟨y,hy,he⟩ := A.overlap B h
    have hcov : A.core ⊆ U ∪ B.fullᶜ := by
      intro z hz
      by_cases hb' : z ∈ B.full
      · exact Or.inl (H z hz hb')
      · exact Or.inr hb'
    obtain ⟨z,hz,hz' ,hz''⟩ :=
      hs U B.fullᶜ isOpen_interior B.full_closed.isOpen_compl hcov
        ⟨y,hy,H y hy he⟩ ⟨x,hx,hn⟩
    exact hz'' (interior_subset hz' (A.full_sub (A.core_sub hz)))
  have hcl : A.full ⊆ closure A.core := by
    have h₁ : ContinuousOn A.f (closure (Ioo A.a A.b)) := by
      rw [closure_Ioo A.lt.ne]
      exact fun t ht => (A.cf _ ht).continuousWithinAt
    have h₂ := h₁.image_closure
    rwa [closure_Ioo A.lt.ne] at h₂
  have hmem : A.f A.a ∈ B.full :=
    closure_minimal hsub B.full_closed (hcl ⟨A.a, left_mem_Icc.mpr A.lt.le, rfl⟩)
  rcases B.trichotomy hmem with he|he|he
  · exact he
  · exact (A.ends_ne (he.trans h.symm)).elim
  · exact (hB _ he ha).elim

private def cut (s t : ℝ) (h : s < t) (ha : A.a ≤ s) (hb : t ≤ A.b) : Arc X O where
  a := s
  b := t
  lt := h
  f := A.f
  g := A.g
  cf r hr := A.cf r (Icc_subset_Icc ha hb hr)
  cg := A.cg
  mem r hr := A.mem r (Icc_subset_Icc ha hb hr)
  left r hr := A.left r (Icc_subset_Icc ha hb hr)
  localInv r hr := A.localInv r (Icc_subset_Icc ha hb hr)
  pos r hr := A.pos r (Icc_subset_Icc ha hb hr)
  lower r hr := A.lower r (Icc_subset_Icc ha hb hr)

end Arc

/-- I and J are the incoming and outgoing boundary points. -/
private def Atlas (X : Set E) (O : E → (E → ℝ) → Prop) (I J : Set E) : Prop :=
  ∀ x ∈ X, ∃ A : Arc X O, x ∈ A.full ∧
    (∀ t ∈ Ioc A.a A.b, A.f t ∉ I) ∧
    ∀ᶠ z in 𝓝 x, z ∈ X → ∃ t ∈ Icc A.a A.b, A.f t = z ∧ (t = A.b → z ∈ J)

variable {I J : Set E}

/-- A finite cut set has a first cut to the right whenever the right
endpoint is a cut. -/
private lemma next_cut (A : Arc X O) {V : Set E} (hV : V.Finite)
    (hb : A.f A.b ∈ V) (hi : ∀ t ∈ Ioc A.a A.b, A.f t ∉ I)
    (s : ℝ) (hs : s ∈ Ico A.a A.b) :
    ∃ B : Arc X O, B.f B.a = A.f s ∧ B.f B.b ∈ V \ I ∧ ∀ x ∈ B.core, x ∉ V := by
  let S := {t | t ∈ Ioc s A.b ∧ A.f t ∈ V}
  have hfin : S.Finite := by
    apply (hV.image A.g).subset
    intro t ht
    exact ⟨A.f t, ht.2, A.left _ ⟨hs.1.trans ht.1.1.le,ht.1.2⟩⟩
  obtain ⟨t,ht,hm⟩ := hfin.exists_minimal ⟨A.b, ⟨hs.2,le_rfl⟩, hb⟩
  refine ⟨A.cut s t ht.1.1 hs.1 ht.1.2, rfl,
    ⟨ht.2,hi _ ⟨hs.1.trans_lt ht.1.1,ht.1.2⟩⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩ he
  exact hu.2.not_ge (hm (show u ∈ S from ⟨⟨hu.1,hu.2.le.trans ht.1.2⟩,he⟩) hu.2.le)

/-- Follow positive arcs from every cut except outgoing boundary points.
The first-cut rule makes the resulting endpoint map injective. -/
private lemma compact_count (H : Atlas X O I J) {K : Set E} (hK : IsCompact K)
    (hsub : K ⊆ X) (hsat : ∀ x ∈ K, ∀ y, JoinedIn X x y → y ∈ K)
    {S : Set E} (hS : S.Finite) (hsk : S ⊆ K) (hsi : S ⊆ I) (hJ : J.Finite) :
    S.ncard ≤ J.ncard := by
  classical
  let good (A : Arc X O) :=
    A.full ⊆ K ∧ ∀ t ∈ Ioc A.a A.b, A.f t ∉ I
  let U (A : {A : Arc X O // good A}) :=
    interior {z | z ∈ X → ∃ t ∈ Icc A.val.a A.val.b,
      A.val.f t = z ∧ (t = A.val.b → z ∈ J)}
  have hcov : K ⊆ ⋃ A, U A := by
    intro x hx
    obtain ⟨A,ha,hi,he⟩ := H x (hsub hx)
    have hg : good A := ⟨fun y hy => hsat x hx y (A.joined ha hy),hi⟩
    exact mem_iUnion.mpr ⟨⟨A,hg⟩,mem_interior_iff_mem_nhds.mpr he⟩
  obtain ⟨D,hd⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) hcov
  let V := S ∪ (fun A : {A : Arc X O // good A} => A.val.f A.val.b) '' (D : Set _)
  have hv : V.Finite := hS.union (D.finite_toSet.image _)
  have hk : V ⊆ K := by
    rintro x (hx|⟨A,_,rfl⟩)
    · exact hsk hx
    · exact A.property.1 ⟨_,right_mem_Icc.mpr A.val.lt.le,rfl⟩
  have step : ∀ x ∈ V \ J, ∃ B : Arc X O, B.f B.a = x ∧ B.f B.b ∈ V \ I ∧
      ∀ y ∈ B.core, y ∉ V := by
    intro x hx
    obtain ⟨A,h⟩ := mem_iUnion.mp (hd (hk hx.1))
    obtain ⟨ha,he⟩ := mem_iUnion.mp h
    obtain ⟨s,hs,heq,hn⟩ := interior_subset he (hsub (hk hx.1))
    have hb : A.val.f A.val.b ∈ V := Or.inr ⟨A,ha,rfl⟩
    rw [← heq]
    exact next_cut A.val hv hb A.property.2 s ⟨hs.1,hs.2.lt_of_ne (mt hn hx.2)⟩
  by_cases hx : (V \ J).Nonempty
  swap
  · exact ncard_le_ncard (subset_union_left.trans (sdiff_eq_empty.mp
      (not_nonempty_iff_eq_empty.mp hx))) hJ
  have : Nonempty (Arc X O) := ⟨(step _ hx.choose_spec).choose⟩
  choose! B hB using step
  let f (x : E) := (B x).f (B x).b
  have him (x) (hx : x ∈ V \ J) : f x ∈ V \ S :=
    ⟨(hB x hx).2.1.1,fun hs => (hB x hx).2.1.2 (hsi hs)⟩
  have hin : InjOn f (V \ J) := by
    intro x hx y hy he
    have ha := (hB x hx).1
    have hb := (hB y hy).1
    exact ha.symm.trans (((B x).incoming (B y) he (ha.symm ▸ hx.1)
      (hb.symm ▸ hy.1) (him y hy).1 (hB x hx).2.2 (hB y hy).2.2).trans hb)
  have h₁ := ncard_le_ncard_of_injOn f him hin hv.sdiff
  have h₂ := ncard_sdiff_add_ncard_of_subset (show S ⊆ V from subset_union_left) hv
  have h₃ := ncard_sdiff_add_ncard_of_subset (inter_subset_left : V ∩ J ⊆ V) hv
  have h₄ := ncard_le_ncard (inter_subset_right : V ∩ J ⊆ J) hJ
  rw [sdiff_self_inter] at h₃
  omega

private lemma count_bad (H : Atlas X O I J) {Z : Set E}
    (hc : IsCompact (closure X)) (hz : closure X ⊆ X ∪ Z)
    (hi : I ⊆ X) (hI : I.Finite) (hJ : J.Finite) :
    (I \ {x | ∃ z ∈ closure (pathComponentIn X x), z ∈ Z}).ncard ≤ J.ncard := by
  let S := I \ {x | ∃ z ∈ closure (pathComponentIn X x), z ∈ Z}
  have hS : S.Finite := hI.sdiff
  let K := ⋃ x ∈ S, pathComponentIn X x
  have hK : IsCompact K := by
    apply hS.isCompact_biUnion
    intro x hx
    refine hc.of_isClosed_subset ?_ (pathComponentIn_subset.trans subset_closure)
    apply isClosed_of_closure_subset
    intro z hmem
    have hzx : z ∈ X := (hz (closure_mono pathComponentIn_subset hmem)).resolve_right
      (fun he => hx.2 ⟨z,hmem,he⟩)
    obtain ⟨A,ha,_,he⟩ := H z hzx
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hmem).and_eventually he).exists
    obtain ⟨t,ht,ht',_⟩ := hy' (pathComponentIn_subset hy)
    exact (show JoinedIn X x y from hy).trans (A.joined ⟨t,ht,ht'⟩ ha)
  refine compact_count H hK ?_ ?_ hS ?_ (fun _ h => h.1) hJ
  · exact iUnion_subset fun _ => iUnion_subset fun _ => pathComponentIn_subset
  · intro x hx y hy
    obtain ⟨z,h⟩ := mem_iUnion.mp hx
    obtain ⟨hz,he⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,(show JoinedIn X z x from he).trans hy⟩⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx, JoinedIn.refl (hi hx.1)⟩⟩

end Arcs

section Coordinates

variable {g : Space n → Space n} {x : Space n}

@[simp] private lemma axis_zero : axis n 0 = 1 := by
  simp [axis]

@[simp] private lemma trans_zero (g : Space n → Space n) (x : Space n) :
    transverse g x 0 = 0 := by
  simp [transverse]

private lemma trans_cd (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (transverse g) :=
  hg.sub (((contDiff_euclidean.mp hg) 0).smul contDiff_const)

private lemma dtrans_zero (hg : ContDiff ℝ 1 g) (v : Space n) :
    fderiv ℝ (transverse g) x v 0 = 0 := by
  let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd := p.hasFDerivAt.comp x ((trans_cd hg).differentiable one_ne_zero x).hasFDerivAt
  have he : p ∘ transverse g = fun _ => 0 := funext (trans_zero g)
  rw [he] at hd
  have hz := hd.unique (hasFDerivAt_const (0:ℝ) x)
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L v) hz

private noncomputable def D (g : Space n → Space n) (x : Space n)
    (L : Space n →L[ℝ] ℝ) := fderiv ℝ (transverse g) x + L.smulRight (axis n)

private noncomputable def basis (n : ℕ) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis

private lemma jac_row (hg : ContDiff ℝ 1 g) (L : Space n →L[ℝ] ℝ) :
    jac g x L = ((LinearMap.toMatrix (basis n) (basis n)
      (fderiv ℝ (transverse g) x).toLinearMap).updateRow 0
        (fun j => L (basis n j))).det := by
  change LinearMap.det (D g x L).toLinearMap = _
  rw [← LinearMap.det_toMatrix (basis n)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.updateRow_apply,LinearMap.toMatrix_apply]
  by_cases he : i = 0
  · subst i
    simp [basis, D, OrthonormalBasis.coe_toBasis_repr_apply, dtrans_zero hg]
  · simp [basis, D, OrthonormalBasis.coe_toBasis_repr_apply, axis,
      he]

private lemma jac_add (hg : ContDiff ℝ 1 g) (L M : Space n →L[ℝ] ℝ) :
    jac g x (L + M) = jac g x L + jac g x M := by
  rw [jac_row hg,jac_row hg,jac_row hg]
  exact Matrix.det_updateRow_add _ _ (fun j => L (basis n j)) (fun j => M (basis n j))

private lemma jac_smul (hg : ContDiff ℝ 1 g) (r : ℝ) (L : Space n →L[ℝ] ℝ) :
    jac g x (r • L) = r * jac g x L := by
  rw [jac_row hg,jac_row hg]
  exact Matrix.det_updateRow_smul _ _ r (fun j => L (basis n j))

private noncomputable def equiv {L : Space n →L[ℝ] ℝ} (h : jac g x L ≠ 0) :
    Space n ≃L[ℝ] Space n :=
  ((D g x L).toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv

/-- Cramer's rule on the tangent line of a regular fiber. -/
private lemma tangent (hg : ContDiff ℝ 1 g) {L : Space n →L[ℝ] ℝ} {v : Space n}
    (hv : D g x L v = axis n) (M : Space n →L[ℝ] ℝ) :
    jac g x M = M v * jac g x L := by
  have hl : L v = 1 := by
    have h := congrArg (fun z : Space n => z 0) hv
    simpa [D,dtrans_zero hg] using h
  have hd : fderiv ℝ (transverse g) x v = 0 := by
    simpa [D,hl] using hv
  have hz : jac g x (M + (-M v) • L) = 0 := by
    by_contra hn
    have he : equiv hn v = 0 := by
      change D _ _ _ v = _
      simp [D,hd,hl]
    have hzero := (equiv hn).injective (he.trans (map_zero _).symm)
    simp [hzero] at hl
  rw [jac_add hg,jac_smul hg,neg_mul] at hz
  exact sub_eq_zero.mp hz

private lemma jac_cont (hg : ContDiff ℝ 1 g) (L : Space n →L[ℝ] ℝ) :
    Continuous (fun x => jac g x L) :=
  ContinuousLinearMap.continuous_det.comp
    (((trans_cd hg).continuous_fderiv one_ne_zero).add
      (continuous_const (y := L.smulRight (axis n))))

private noncomputable def coord (g : Space n → Space n) (L : Space n →L[ℝ] ℝ)
    (y : Space n) := transverse g y + L y • axis n

private lemma coord_deriv (hg : ContDiff ℝ 1 g) (L : Space n →L[ℝ] ℝ) :
    HasFDerivAt (coord g L) (D g x L) x :=
  ((trans_cd hg).differentiable one_ne_zero x).hasFDerivAt.add
    (L.hasFDerivAt.smul_const _)

private def valid (g : Space n → Space n) (σ : ℝ) (L : Space n →L[ℝ] ℝ)
    (f : ℝ → Space n) (t : ℝ) : Prop :=
  (0 < g (f t) 0 ∧ transverse g (f t) = 0) ∧ L (f t) = t ∧
    (∀ᶠ y in 𝓝 (f t), y ∈ fiber g → f (L y) = y) ∧ 0 < σ * jac g (f t) L ∧
    ∃ v, HasDerivAt f v t ∧ D g (f t) L v = axis n

/-- The positive ray corresponds in these local coordinates to a line. -/
private lemma chart_exists (hg : ContDiff ℝ 1 g) (hr : Regular g)
    (hx : x ∈ fiber g) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ (L : Space n →L[ℝ] ℝ) (f : ℝ → Space n), f (L x) = x ∧
      ∀ᶠ t in 𝓝 (L x), valid g σ L f t := by
  obtain ⟨M,hm⟩ := (hr x hx).1
  obtain ⟨L,hl⟩ : ∃ L, 0 < σ * jac g x L := by
    rcases (mul_ne_zero hσ hm).lt_or_gt with hn|hp
    · refine ⟨(-1:ℝ) • M, ?_⟩
      rw [jac_smul hg,neg_one_mul,mul_neg]
      exact neg_pos.mpr hn
    exact ⟨M,hp⟩
  have hdet : jac g x L ≠ 0 := right_ne_zero_of_mul hl.ne'
  have hcd : ContDiff ℝ 1 (coord g L) :=
    (trans_cd hg).add (L.contDiff.smul contDiff_const)
  have hs : HasStrictFDerivAt (coord g L) (equiv hdet : Space n →L[ℝ] Space n) x := by
    change HasStrictFDerivAt _ (D _ _ _) _
    rw [← (coord_deriv hg L).fderiv]
    exact hcd.hasStrictFDerivAt one_ne_zero
  let e := hs.toOpenPartialHomeomorph (coord g L)
  have hsrc : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  let p : ℝ → Space n := fun t => t • axis n
  let f := e.symm ∘ p
  have hc : Continuous p := continuous_id.smul continuous_const
  have heq : p (L x) = e x := by
    change _ = coord g L x
    simp [coord,hx.2.2,p]
  have hfx : f (L x) = x := (congrArg e.symm heq).trans (e.left_inv hsrc)
  refine ⟨L,f,hfx,?_⟩
  have ht : p (L x) ∈ e.target := heq.symm ▸ e.map_source hsrc
  have hf : ContinuousAt f (L x) := (e.continuousAt_symm ht).comp hc.continuousAt
  have hp : ∀ᶠ y in 𝓝 x, 0 < g y 0 :=
    (((contDiff_euclidean.mp hg) 0).continuous.continuousAt) (lt_mem_nhds hx.2.1)
  have hj : ∀ᶠ y in 𝓝 x, 0 < σ * jac g y L :=
    ((continuous_const.mul (jac_cont hg L)).continuousAt) (lt_mem_nhds hl)
  rw [← hfx] at hp hj
  filter_upwards [hc.continuousAt (e.open_target.mem_nhds ht),
      hf.tendsto.eventually hp, hf.tendsto.eventually hj] with t ht hp hj
  have hsrc' : f t ∈ e.source := e.map_target ht
  have hco : coord g L (f t) = t • axis n := e.right_inv ht
  have hlt : L (f t) = t := by
    have h := congrArg (fun z : Space n => z 0) hco
    simpa [coord] using h
  have htr : transverse g (f t) = 0 := by
    simpa [coord,hlt] using hco
  refine ⟨⟨hp,htr⟩, hlt, ?_, hj, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hsrc'] with y hy hmem
    have hh : p (L y) = e y := by
      change _ = coord g L y
      simp [coord,hmem.2.2,p]
    exact (congrArg e.symm hh).trans (e.left_inv hy)
  · have hdet' := right_ne_zero_of_mul hj.ne'
    let A := equiv hdet'
    have hd : HasFDerivAt e (A : Space n →L[ℝ] Space n) (e.symm (p t)) :=
      coord_deriv hg L
    have hinv := e.hasFDerivAt_symm ht hd
    have hp' : HasDerivAt p (axis n) t := by
      simpa [p] using (hasDerivAt_id' t).smul_const (axis n)
    exact ⟨A.symm (axis n), hinv.comp_hasDerivAt t hp', A.apply_symm_apply _⟩

private lemma ordered {r : ℝ → ℝ} {c d : ℝ} (h : HasDerivAt r d c) (hd : 0 < d) :
    ∀ᶠ t in 𝓝 c, (t < c → r t < r c) ∧ (c < t → r c < r t) := by
  have he : ∀ᶠ t in 𝓝[≠] c, 0 < slope r c t := h.tendsto_slope (lt_mem_nhds hd)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
  rcases eq_or_ne t c with rfl|hne
  · simp
  have hs := ht hne
  rw [slope_def_field,div_pos_iff] at hs
  rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> constructor <;> intro <;> linarith

private lemma narrow {P : ℝ → Prop} {c : ℝ} (h : ∀ᶠ t in 𝓝 c, P t) :
    ∃ a b, a < c ∧ c < b ∧ ∀ ⦃t⦄, t ∈ Icc a b → P t := by
  obtain ⟨u,v,⟨hu,hv⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a,ha,hac⟩ := exists_between hu
  obtain ⟨b,hcb,hb⟩ := exists_between hv
  exact ⟨a,b,hac,hcb,fun _ ht => hs ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩⟩

private lemma window {r : ℝ → ℝ} {c : ℝ} {P I J : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 c, P t) (hc : r c ≤ 1) (hcont : ContinuousAt r c)
    (hi : ∀ t, r t < 1 → I t)
    (hd : r c = 1 → ∃ d, HasDerivAt r d c ∧ (d < 0 ∨ 0 < d ∧ I c ∧ J c)) :
    ∃ a b, a < b ∧ c ∈ Icc a b ∧
      (∀ t ∈ Icc a b, P t ∧ r t ≤ 1) ∧
      (∀ t ∈ Ioc a b, I t) ∧
      ∀ᶠ t in 𝓝 c, r t ≤ 1 → t ∈ Icc a b ∧ (t = b → J t) := by
  rcases hc.eq_or_lt with he|hl
  · obtain ⟨d,h₁,h₂⟩ := hd he
    rcases h₂ with hneg|⟨hpos,hI,hJ⟩
    · have ho := ordered h₁.neg (neg_pos.mpr hneg)
      obtain ⟨a,b,ha,hb,h⟩ := narrow (hP.and ho)
      refine ⟨c,b,hb,left_mem_Icc.mpr hb.le,?_,?_,?_⟩
      · intro t ht
        obtain ⟨hp,_,hr⟩ := h (Icc_subset_Icc_left ha.le ht)
        refine ⟨hp,?_⟩
        rcases ht.1.eq_or_lt with rfl|h'
        · exact hc
        · exact (neg_lt_neg_iff.mp (hr h')).le.trans hc
      · intro t ht
        have hr := (h (show t ∈ Icc a b from ⟨(ha.trans ht.1).le,ht.2⟩)).2.2 ht.1
        exact hi t ((neg_lt_neg_iff.mp hr).trans_le hc)
      · filter_upwards [Ioo_mem_nhds ha hb,ho] with t ht hr hrt
        have htc : c ≤ t := le_of_not_gt fun h' =>
          (neg_lt_neg_iff.mp (hr.1 h')).not_ge (hrt.trans_eq he.symm)
        exact ⟨⟨htc,ht.2.le⟩,fun et => (ht.2.ne et).elim⟩
    · have ho := ordered h₁ hpos
      obtain ⟨a,b,ha,hb,h⟩ := narrow (hP.and ho)
      refine ⟨a,c,ha,right_mem_Icc.mpr ha.le,?_,?_,?_⟩
      · intro t ht
        obtain ⟨hp,hr,_⟩ := h (Icc_subset_Icc_right hb.le ht)
        exact ⟨hp, (ht.2.eq_or_lt.elim (fun e => e.symm ▸ hc)
          (fun h' => (hr h').le.trans hc))⟩
      · intro t ht
        rcases ht.2.eq_or_lt with rfl|h'
        · exact hI
        exact hi t (((h ⟨ht.1.le,(h'.trans hb).le⟩).2.1 h').trans_le hc)
      · filter_upwards [Ioo_mem_nhds ha hb,ho] with t ht hr hrt
        have htc : t ≤ c := le_of_not_gt fun h' =>
          (hr.2 h').not_ge (hrt.trans_eq he.symm)
        exact ⟨⟨ht.1.le,htc⟩,fun et => et.symm ▸ hJ⟩
  · have hl' : ∀ᶠ t in 𝓝 c, r t < 1 := hcont (gt_mem_nhds hl)
    obtain ⟨a,b,ha,hb,h⟩ := narrow (hP.and hl')
    refine ⟨a,b,ha.trans hb,⟨ha.le,hb.le⟩,fun t ht => ⟨(h ht).1,(h ht).2.le⟩,
      fun t ht => hi t (h (Ioc_subset_Icc_self ht)).2,?_⟩
    filter_upwards [Ioo_mem_nhds ha hb] with t ht _
    exact ⟨Ioo_subset_Icc_self ht,fun et => (ht.2.ne et).elim⟩

private def oriented (g : Space n → Space n) (σ : ℝ)
    (x : Space n) (m : Space n → ℝ) : Prop :=
  ∃ M : Space n →L[ℝ] ℝ, m = M ∧ 0 < σ * jac g x M

private lemma outward {σ : ℝ} {L : Space n →L[ℝ] ℝ}
    {f : ℝ → Space n} {c : ℝ} (hg : ContDiff ℝ 1 g) (hr : Regular g)
    (hf : valid g σ L f c) (he : radiusSq (f c) = 1) :
    ∃ d, HasDerivAt (radiusSq ∘ f) d c ∧
      (d < 0 ∨ 0 < d ∧ f c ∉ hits g (-σ) ∧ f c ∈ hits g σ) := by
  obtain ⟨v,hv,hv'⟩ := hf.2.2.2.2
  let M := fderiv ℝ radiusSq (f c)
  have hm : HasFDerivAt radiusSq M (f c) :=
    (((contDiff_id (𝕜 := ℝ) (E := Space n) (n := 1)).norm_sq ℝ).differentiable
      one_ne_zero _).hasFDerivAt
  have hx : f c ∈ fiber g := ⟨he.le,hf.1⟩
  refine ⟨M v,hm.comp_hasDerivAt c hv,?_⟩
  have hj : jac g (f c) M = M v * jac g (f c) L := tangent hg hv' M
  have hn : M v ≠ 0 := left_ne_zero_of_mul (hj ▸ (hr _ hx).2 he)
  rcases hn.lt_or_gt with hneg|hpos
  · exact Or.inl hneg
  have hp : 0 < σ * jac g (f c) M := by
    rw [hj,mul_left_comm]
    exact mul_pos hpos hf.2.2.2.1
  refine Or.inr ⟨hpos,?_,⟨hx,he⟩,hp⟩
  rintro ⟨_,h⟩
  rw [neg_mul,neg_pos] at h
  exact h.not_ge hp.le

private lemma make_atlas (hg : ContDiff ℝ 1 g) (hr : Regular g)
    {σ : ℝ} (hσ : σ ≠ 0) :
    Atlas (fiber g) (oriented g σ) (hits g (-σ)) (hits g σ) := by
  intro x hx
  obtain ⟨L,f,hfx,hvalid⟩ := chart_exists hg hr hx hσ
  let c := L x
  have hc : valid g σ L f c := hvalid.self_of_nhds
  obtain ⟨_,hder,_⟩ := hc.2.2.2.2
  have hcont : Continuous (radiusSq (n := n)) := continuous_norm.pow 2
  have hle : radiusSq (f c) ≤ 1 := by rw [show f c = x from hfx]; exact hx.1
  obtain ⟨a,b,hab,hab',hgood,hi,hcov⟩ := window
    (r := radiusSq ∘ f) (I := fun t => f t ∉ hits g (-σ))
    (J := fun t => f t ∈ hits g σ) hvalid hle
    (hcont.continuousAt.comp hder.continuousAt)
    (fun t ht h => ht.ne h.1.2) (outward hg hr hc)
  let A : Arc (fiber g) (oriented g σ) := {
    a := a
    b := b
    lt := hab
    f := f
    g := L
    cf := by
      intro t ht
      obtain ⟨v,hv,_⟩ := (hgood t ht).1.2.2.2.2
      exact hv.continuousAt
    cg := L.continuous
    mem := fun t ht => ⟨(hgood t ht).2,(hgood t ht).1.1⟩
    left := fun t ht => (hgood t ht).1.2.1
    localInv := fun t ht => (hgood t ht).1.2.2.1
    pos := fun t ht => ⟨L,rfl,(hgood t ht).1.2.2.2.1⟩
    lower := by
      rintro t ht _ ⟨M,rfl,hm⟩
      obtain ⟨v,hv,hv'⟩ := (hgood t ht).1.2.2.2.2
      rw [tangent hg hv' M, mul_left_comm] at hm
      have hp := pos_of_mul_pos_left hm (hgood t ht).1.2.2.2.1.le
      have ho := ordered (M.hasFDerivAt.comp_hasDerivAt t hv) hp
      filter_upwards [ho.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
      exact hs.1 hs'
  }
  refine ⟨A,⟨c,hab',hfx⟩,hi,?_⟩
  have hnear := hc.2.2.1
  rw [show f c = x from hfx] at hnear
  filter_upwards [hnear,L.continuous.continuousAt.tendsto.eventually hcov] with z hz he hmem
  have hz' := hz hmem
  have hw := he (show radiusSq (f (L z)) ≤ 1 by rw [hz']; exact hmem.1)
  exact ⟨L z,hw.1,hz',fun h => hz' ▸ hw.2 h⟩

end Coordinates

section Compact

variable {g : Space n → Space n}

private lemma compact_fiber (hg : ContDiff ℝ 1 g) :
    IsCompact (closure (fiber g)) ∧
      closure (fiber g) ⊆ fiber g ∪ {x | g x = 0} := by
  let B := {x : Space n | radiusSq x ≤ 1}
  have hb : IsCompact B := by
    have he : B = closedBall 0 1 := by
      ext x
      simp [B,radiusSq,sq_le_one_iff_abs_le_one]
    rw [he]
    exact isCompact_closedBall _ _
  let K := B ∩ ({x | 0 ≤ g x 0} ∩ {x | transverse g x = 0})
  have hk : IsCompact K :=
    hb.inter_right ((isClosed_le continuous_const ((contDiff_euclidean.mp hg) 0).continuous).inter
      (isClosed_eq (trans_cd hg).continuous continuous_const))
  have hsub : closure (fiber g) ⊆ K :=
    closure_minimal (fun _ h => ⟨h.1,h.2.1.le,h.2.2⟩) hk.isClosed
  refine ⟨hk.of_isClosed_subset isClosed_closure hsub,?_⟩
  intro x hx
  obtain ⟨h,h₀,htr⟩ := hsub hx
  change 0 ≤ g x 0 at h₀
  change transverse g x = 0 at htr
  rcases h₀.eq_or_lt with hz|hp
  · right
    simpa [transverse,hz.symm] using htr
  · exact Or.inl ⟨h,hp,htr⟩

private lemma compact_boundary (hg : ContDiff ℝ 1 g)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖g x‖ = 1) : IsCompact (boundary g) := by
  obtain ⟨hc,hsub⟩ := compact_fiber hg
  have he : boundary g = closure (fiber g) ∩ {x | radiusSq x = 1} := by
    ext x
    refine ⟨fun h => ⟨subset_closure h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    refine (hsub h.1).resolve_right ?_
    intro hz
    have hr : ‖x‖ ^ 2 = 1 := h.2
    have hn : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    have hx := hb x hn
    simp [show g x = 0 from hz] at hx
  rw [he]
  exact hc.inter_right (isClosed_eq (continuous_norm.pow 2) continuous_const)

private lemma finite_hits (hg : ContDiff ℝ 1 g) (hr : Regular g)
    (hc : IsCompact (boundary g)) {σ : ℝ} (hσ : σ ≠ 0) :
    (hits g σ).Finite := by
  classical
  have H := make_atlas hg hr (neg_ne_zero.mpr hσ)
  rw [neg_neg] at H
  have hlocal (x : Space n) (hx : x ∈ boundary g) :
      ∃ y, ∀ᶠ z in 𝓝 x, z ∈ hits g σ → z = y := by
    obtain ⟨A,_,hi,he⟩ := H x hx.1
    refine ⟨A.f A.a,?_⟩
    filter_upwards [he] with z hz hs
    obtain ⟨t,ht,heq,_⟩ := hz hs.1.1
    rcases ht.1.eq_or_lt with he|hl
    · exact heq.symm.trans (congrArg A.f he.symm)
    · exact (hi _ ⟨hl,ht.2⟩ (heq.symm ▸ hs)).elim
  choose! y hy using hlocal
  obtain ⟨T,_,hT⟩ := hc.elim_nhds_subcover
    (fun x => {z | z ∈ hits g σ → z = y x}) hy
  apply (T.finite_toSet.image y).subset
  intro x hx
  obtain ⟨i,he⟩ := mem_iUnion.mp (hT hx.1)
  obtain ⟨hi,h⟩ := mem_iUnion.mp he
  exact ⟨i, hi, (h hx).symm⟩

private lemma bound (hg : ContDiff ℝ 1 g) (hr : Regular g)
    (hc : IsCompact (boundary g)) {σ : ℝ} (hσ : σ ≠ 0) :
    (hits g (-σ)).ncard ≤ (hits g σ).ncard + (boundary g ∩ successful g).ncard := by
  have hp := finite_hits hg hr hc hσ
  have hm := finite_hits hg hr hc (neg_ne_zero.mpr hσ)
  obtain ⟨hcl,hsub⟩ := compact_fiber hg
  have hd : (hits g (-σ) \ successful g).ncard ≤ (hits g σ).ncard :=
    count_bad (make_atlas hg hr hσ) hcl hsub (fun _ h => h.1.1) hm hp
  have hfin : (boundary g).Finite := by
    apply (hm.union hp).subset
    intro x hx
    have hj := (hr x hx.1).2 hx.2
    rcases (mul_ne_zero hσ hj).lt_or_gt with h|h
    · exact Or.inl ⟨hx, by rw [neg_mul]; exact neg_pos.mpr h⟩
    · exact Or.inr ⟨hx,h⟩
  have hle := ncard_le_ncard
    (show hits g (-σ) ∩ successful g ⊆ boundary g ∩ successful g from
      fun _ h => ⟨h.1.1,h.2⟩) (hfin.inter_of_left _)
  have he := ncard_sdiff_add_ncard_of_subset
    (inter_subset_left : hits g (-σ) ∩ successful g ⊆ hits g (-σ)) hm
  rw [sdiff_self_inter] at he
  omega

end Compact

private lemma result : ∀ (n : ℕ) (g : Space n → Space n), ContDiff ℝ 1 g →
    (∀ x : Space n, ‖x‖ = 1 → ‖g x‖ = 1) → Regular g →
      (degree g).natAbs ≤ (boundary g ∩ successful g).ncard ∧
      (degree g ≠ 0 → ∃ x ∈ boundary g, ∃ z, g z = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ y, JoinedIn (fiber g) x y ∧ dist y z < ε) := by
  intro n g hg hb hr
  have hc := compact_boundary hg hb
  have hp := bound hg hr hc (one_ne_zero : (1:ℝ) ≠ 0)
  have hm := bound hg hr hc (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
  rw [neg_neg] at hm
  have hd : (degree g).natAbs ≤ (boundary g ∩ successful g).ncard := by
    unfold degree
    omega
  refine ⟨hd,?_⟩
  intro hn
  have hpos : 0 < (boundary g ∩ successful g).ncard := by omega
  have hs : (boundary g ∩ successful g).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at hpos
  obtain ⟨x,hx,z,hz,hg₀⟩ := hs
  refine ⟨x,hx,z,hg₀,?_⟩
  intro ε hε
  obtain ⟨y,hy,hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
  exact ⟨y,hy,dist_comm z y ▸ hdist⟩

end OMA.S_mo_187009

theorem OMA.solution : type_of% @OMA.S_mo_187009.main :=
  OMA.S_mo_187009.result
