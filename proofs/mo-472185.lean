import OMAStatements.S_mo_472185

open Set OMA.S_mo_472185
open scoped ENNReal

private def pt (a b c : ℝ) : Space := WithLp.toLp 2 ![a,b,c]
private abbrev X (p : Space) := p.ofLp 0
private abbrev Y (p : Space) := p.ofLp 1
private abbrev Z (p : Space) := p.ofLp 2
private noncomputable abbrev T (p : Space) := Z p / 10
private abbrev U (p : Space) := 2 * X p - Y p
private abbrev V (p : Space) := X p + 2 * Y p
private def apex : Space := pt 0 0 0
private def baseMid : Space := pt 0 0 10
private def east : Space := pt 2 (-1) 10
private def north : Space := pt 1 2 10
private def west : Space := pt (-2) 1 10
private def south : Space := pt (-1) (-2) 10
private def corner : Space := pt (-2) (-2) 10

@[simp] private lemma xp (a b c : ℝ) : X (pt a b c) = a := rfl
@[simp] private lemma yp (a b c : ℝ) : Y (pt a b c) = b := rfl
@[simp] private lemma zp (a b c : ℝ) : Z (pt a b c) = c := rfl

@[simp] private lemma tp (a b c : ℝ) : T (pt a b c) = c/10 := rfl
@[simp] private lemma up (a b c : ℝ) : U (pt a b c) = 2*a-b := rfl
@[simp] private lemma vp (a b c : ℝ) : V (pt a b c) = a+2*b := rfl

private lemma xyz_ext {p q : Space} (hx : X p = X q) (hy : Y p = Y q)
    (hz : Z p = Z q) : p = q := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext i
  fin_cases i <;> assumption

private def turn : Space ≃ᵢ Space where
  toEquiv := {
    toFun := fun p => pt (-Y p) (X p) (Z p)
    invFun := fun p => pt (Y p) (-X p) (Z p)
    left_inv := fun p => xyz_ext (by simp) (by simp) (by simp)
    right_inv := fun p => xyz_ext (by simp) (by simp) (by simp) }
  isometry_toFun := Isometry.of_dist_eq (fun p q => by
    change dist (pt (-Y p) (X p) (Z p)) (pt (-Y q) (X q) (Z q)) = dist p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change |(-Y p) - (-Y q)| ^ 2 + |X p - X q| ^ 2 + |Z p - Z q| ^ 2 =
      |X p - X q| ^ 2 + |Y p - Y q| ^ 2 + |Z p - Z q| ^ 2
    rw [show -Y p - -Y q = -(Y p - Y q) by ring, abs_neg]
    ring)

private def pyramid : Set Space := {p | T p ≤ 1 ∧ -X p ≤ 2*T p ∧ X p ≤ 2*T p ∧
  -Y p ≤ 2*T p ∧ 3*Y p-X p ≤ 5*T p ∧ 3*X p+Y p ≤ 5*T p}

private def plus : Set Space := {p ∈ pyramid | 0 ≤ U p ∧ 0 ≤ V p}
private def minus : Set Space := {p ∈ pyramid | U p ≤ 0 ∧ V p ≤ 0}
private noncomputable def tetraVerts (a b : Space) : Finset Space := by
  classical
  exact {apex, baseMid, a, b}

private def tetra (a b : Space) : Set Space :=
  convexHull ℝ (tetraVerts a b : Set Space)

private lemma tetra_mem {p a b : Space} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u+v+w ≤ 1)
    (he : (1-(u+v+w)) • apex + u • baseMid + v • a + w • b = p) :
    p ∈ tetra a b := by
  classical
  rw [← he]
  let r : Fin 4 → ℝ := ![1-(u+v+w),u,v,w]
  let f : Fin 4 → Space := ![apex,baseMid,a,b]
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ r i := by
    intro i _
    fin_cases i <;> simp [r, hu, hv, hw, sub_nonneg.mpr h]
  have hs : ∑ i ∈ (Finset.univ : Finset (Fin 4)), r i = 1 := by
    simp [Fin.sum_univ_succ, r] <;> ring
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 4)), f i ∈ tetra a b := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> simp [f, tetraVerts]
  simpa [tetra, r, f, Fin.sum_univ_succ, add_assoc] using (convex_convexHull ℝ _).sum_mem hr hs hf

private lemma plus_subset_tetra : plus ⊆ tetra east north := by
  intro p hp
  rcases hp with ⟨⟨ht,hx,hx',hy,hl,hr⟩,hu,hv⟩
  apply tetra_mem (u := T p - U p/5 - V p/5) (v := U p/5) (w := V p/5)
  · linarith
  · positivity
  · positivity
  · linarith
  · apply xyz_ext <;>
      simp [apex, baseMid, east, north, PiLp.add_apply, PiLp.smul_apply] <;> ring

private lemma minus_subset_tetra : minus ⊆ tetra west corner ∪ tetra south corner := by
  intro p hp
  rcases hp with ⟨⟨ht,hx,hx',hy,hl,hr⟩,hu,hv⟩
  by_cases h : X p ≤ Y p
  · left
    apply tetra_mem (u := T p+(X p)/2) (v := (Y p-X p)/3) (w := -V p/6)
    · linarith
    · linarith
    · linarith
    · linarith
    · apply xyz_ext <;> simp [apex, baseMid, west, corner, PiLp.add_apply, PiLp.smul_apply] <;> ring
  · right
    apply tetra_mem (u := T p+(Y p)/2) (v := X p-Y p) (w := -U p/2)
    · linarith
    · linarith
    · linarith
    · linarith
    · apply xyz_ext <;> simp [apex, baseMid, south, corner, PiLp.add_apply, PiLp.smul_apply] <;> ring


private noncomputable def coord (i : Fin 3) : Space →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap

private noncomputable def tx : Space →ₗ[ℝ] ℝ := (1/10 : ℝ) • coord 2
private noncomputable def ux : Space →ₗ[ℝ] ℝ := 2 • coord 0 - coord 1
private noncomputable def vx : Space →ₗ[ℝ] ℝ := coord 0 + 2 • coord 1

@[simp] private lemma coord_app (p : Space) (i : Fin 3) : coord i p = p.ofLp i := rfl
@[simp] private lemma tx_app (p : Space) : tx p = T p := by simp [tx, div_eq_mul_inv, mul_comm]
@[simp] private lemma ux_app (p : Space) : ux p = U p := by simp [ux, two_nsmul, two_mul]
@[simp] private lemma vx_app (p : Space) : vx p = V p := by simp [vx, two_nsmul, two_mul]

private def region {ι : Type*} (L : ι → Space →ₗ[ℝ] ℝ) (b : ι → ℝ) : Set Space :=
  {p | ∀ i, L i p ≤ b i}

private noncomputable def rows : Fin 6 → Space →ₗ[ℝ] ℝ :=
  ![tx, -coord 0 - 2 • tx, coord 0 - 2 • tx, -coord 1 - 2 • tx,
    3 • coord 1 - coord 0 - 5 • tx, 3 • coord 0 + coord 1 - 5 • tx]

private def bounds : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

private lemma pyramid_region : pyramid = region rows bounds := by
  ext p
  simp [pyramid, region, Fin.forall_fin_succ, rows, bounds, nsmul_eq_mul]

private lemma convex_region {ι : Type*} (L : ι → Space →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    Convex ℝ (region L b) := by
  intro p hp q hq a d ha hd hsum i
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    _ ≤ a * b i + d * b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hp i) ha) (mul_le_mul_of_nonneg_left (hq i) hd)
    _ = b i := by rw [← add_mul, hsum, one_mul]

private lemma convex_pyramid : Convex ℝ pyramid := pyramid_region ▸ convex_region rows bounds

private lemma open_strict {ι : Type*} [Finite ι] (L : ι → Space →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    IsOpen {p | ∀ i, L i p < b i} := by
  rw [show {p | ∀ i, L i p < b i} = ⋂ i, {p | L i p < b i} by ext p; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (L i).continuous_of_finiteDimensional continuous_const

private lemma closed_region {ι : Type*} (L : ι → Space →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    IsClosed (region L b) := by
  rw [show region L b = ⋂ i, {p | L i p ≤ b i} by ext p; simp [region]]
  exact isClosed_iInter fun i => isClosed_le (L i).continuous_of_finiteDimensional continuous_const

private noncomputable def plusRows : Fin 2 → Space →ₗ[ℝ] ℝ := ![-ux, -vx]
private noncomputable def minusRows : Fin 2 → Space →ₗ[ℝ] ℝ := ![ux, vx]
private noncomputable def diag : Space →ₗ[ℝ] ℝ := coord 0 - coord 1

private def first : Set Space := pyramid ∩ region plusRows (fun _ => 0)
private def second : Set Space := pyramid ∩ region minusRows (fun _ => 0) ∩ region (fun _ : Unit => diag) (fun _ => 0)
private def third : Set Space := pyramid ∩ region minusRows (fun _ => 0) ∩ region (fun _ : Unit => -diag) (fun _ => 0)

private lemma mem_first (p : Space) : p ∈ first ↔ p ∈ plus := by
  simp [first, region, plus, plusRows, Fin.forall_fin_succ]
  constructor
  · rintro ⟨h,hu,hv⟩
    exact ⟨⟨h,hu⟩,h,by linarith⟩
  · rintro ⟨⟨h,hu⟩,_,hv⟩
    exact ⟨h,hu,by linarith⟩

private lemma mem_second (p : Space) : p ∈ second ↔ p ∈ minus ∧ X p ≤ Y p := by
  simp [second, minus, minusRows, diag, region, Fin.forall_fin_succ, and_assoc] <;> tauto

private lemma mem_third (p : Space) : p ∈ third ↔ p ∈ minus ∧ Y p ≤ X p := by
  simp [third, minus, minusRows, diag, region, Fin.forall_fin_succ, and_assoc] <;> tauto

private lemma first_tetra : first = tetra east north := by
  apply Subset.antisymm
  · intro p hp
    exact plus_subset_tetra ((mem_first p).mp hp)
  · apply convexHull_min _ (convex_pyramid.inter (convex_region _ _))
    intro p hp
    simp [tetraVerts] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      apply (mem_first _).mpr <;> norm_num [plus, pyramid, apex, baseMid, east, north]

private lemma second_tetra : second = tetra west corner := by
  apply Subset.antisymm
  · intro p hp
    rcases (mem_second p).mp hp with ⟨⟨⟨ht,hx,hx',hy,hl,hr⟩,hu,hv⟩,h⟩
    apply tetra_mem (u := T p+(X p)/2) (v := (Y p-X p)/3) (w := -V p/6)
    · linarith
    · linarith
    · linarith
    · linarith
    · apply xyz_ext <;> simp [apex, baseMid, west, corner, PiLp.add_apply, PiLp.smul_apply] <;> ring
  · apply convexHull_min _ ((convex_pyramid.inter (convex_region _ _)).inter (convex_region _ _))
    intro p hp
    simp [tetraVerts] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      apply (mem_second _).mpr <;> norm_num [minus, pyramid, apex, baseMid, west, corner]

private lemma third_tetra : third = tetra south corner := by
  apply Subset.antisymm
  · intro p hp
    rcases (mem_third p).mp hp with ⟨⟨⟨ht,hx,hx',hy,hl,hr⟩,hu,hv⟩,h⟩
    apply tetra_mem (u := T p+(Y p)/2) (v := X p-Y p) (w := -U p/2)
    · linarith
    · linarith
    · linarith
    · linarith
    · apply xyz_ext <;> simp [apex, baseMid, south, corner, PiLp.add_apply, PiLp.smul_apply] <;> ring
  · apply convexHull_min _ ((convex_pyramid.inter (convex_region _ _)).inter (convex_region _ _))
    intro p hp
    simp [tetraVerts] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      apply (mem_third _).mpr <;> norm_num [minus, pyramid, apex, baseMid, south, corner]

private lemma strict_mem {ι : Type*} [Finite ι] {L : ι → Space →ₗ[ℝ] ℝ} {b : ι → ℝ}
    {p : Space} (h : ∀ i, L i p < b i) : p ∈ interior (region L b) :=
  interior_maximal (fun _ hq i => (hq i).le) (open_strict L b) h

private lemma tetra_interiors :
    (interior (tetra east north)).Nonempty ∧ (interior (tetra west corner)).Nonempty ∧
      (interior (tetra south corner)).Nonempty := by
  rw [← first_tetra, ← second_tetra, ← third_tetra]
  simp only [first, second, third, pyramid_region, interior_inter]
  refine ⟨⟨pt (3/4) (1/4) (15/2), strict_mem ?_, strict_mem ?_⟩,
    ⟨pt (-1) (-1/4) (15/2), ⟨strict_mem ?_, strict_mem ?_⟩, strict_mem ?_⟩,
    ⟨pt (-3/4) (-1) (15/2), ⟨strict_mem ?_, strict_mem ?_⟩, strict_mem ?_⟩⟩
  all_goals
    intro i
    fin_cases i <;> norm_num [rows, bounds, plusRows, minusRows, diag, nsmul_eq_mul]

private def pieceA : Set Space := first ∪ second ∪ third
private def pieceB : Set Space := turn '' pieceA

private lemma mem_pieceA (p : Space) :
    p ∈ pieceA ↔ p ∈ pyramid ∧ ((0 ≤ U p ∧ 0 ≤ V p) ∨ (U p ≤ 0 ∧ V p ≤ 0)) := by
  simp only [pieceA, mem_union, mem_first, mem_second, mem_third, plus, minus, mem_setOf_eq]
  constructor
  · aesop
  · rintro ⟨hp, h | h⟩
    · exact Or.inl (Or.inl ⟨hp, h⟩)
    · rcases le_total (X p) (Y p) with hl | hr
      · exact Or.inl (Or.inr ⟨⟨hp,h⟩,hl⟩)
      · exact Or.inr ⟨⟨hp,h⟩,hr⟩

private lemma upperY {p : Space} (hp : p ∈ pyramid) : Y p ≤ 2*T p := by
  rcases hp with ⟨_,_,_,_,hl,hr⟩
  linarith

@[simp] private lemma xt (p : Space) : X (turn p) = -Y p := rfl
@[simp] private lemma yt (p : Space) : Y (turn p) = X p := rfl
@[simp] private lemma zt (p : Space) : Z (turn p) = Z p := rfl
@[simp] private lemma xit (p : Space) : X (turn.symm p) = Y p := rfl
@[simp] private lemma yit (p : Space) : Y (turn.symm p) = -X p := rfl
@[simp] private lemma zit (p : Space) : Z (turn.symm p) = Z p := rfl

private lemma ti (p : Space) : T (turn.symm p) = T p := rfl
private lemma ui (p : Space) : U (turn.symm p) = V p := by
  change 2*Y p - -X p = _
  ring
private lemma vi (p : Space) : V (turn.symm p) = -U p := by
  change Y p + 2*(-X p) = _
  ring

private lemma mem_pieceB (p : Space) :
    p ∈ pieceB ↔ p ∈ pyramid ∧ ((U p ≤ 0 ∧ 0 ≤ V p) ∨ (0 ≤ U p ∧ V p ≤ 0)) := by
  change p ∈ turn '' pieceA ↔ _
  rw [show p ∈ turn '' pieceA ↔ turn.symm p ∈ pieceA by
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa using hq
    · intro h
      exact ⟨turn.symm p,h,turn.apply_symm_apply p⟩, mem_pieceA]
  simp only [ui,vi,neg_nonneg,neg_nonpos]
  constructor
  · rintro ⟨hp,h | h⟩
    · have hY := upperY hp
      rcases hp with ⟨ht,h1,h2,h3,h4,h5⟩
      simp only [xit,yit,ti] at hY h1 h2 h3 h4 h5 ht
      exact ⟨⟨ht,by linarith,by linarith,by linarith,by linarith,by linarith [h.1]⟩,
        Or.inl ⟨h.2,h.1⟩⟩
    · have hY := upperY hp
      rcases hp with ⟨ht,h1,h2,h3,h4,h5⟩
      simp only [xit,yit,ti] at hY h1 h2 h3 h4 h5 ht
      exact ⟨⟨ht,by linarith,by linarith,by linarith,by linarith,by linarith [h.2]⟩,
        Or.inr ⟨h.2,h.1⟩⟩
  · rintro ⟨hp,h | h⟩
    · have hY := upperY hp
      rcases hp with ⟨ht,h1,h2,h3,h4,h5⟩
      refine ⟨⟨ht,by simp [ti]; linarith,by simp [ti]; linarith,by simp [ti]; linarith,
        by simp [ti]; linarith [h.2],by simp [ti]; linarith⟩, Or.inl ⟨h.2,h.1⟩⟩
    · have hY := upperY hp
      rcases hp with ⟨ht,h1,h2,h3,h4,h5⟩
      refine ⟨⟨ht,by simp [ti]; linarith,by simp [ti]; linarith,by simp [ti]; linarith,
        by simp [ti]; linarith [h.1],by simp [ti]; linarith⟩, Or.inr ⟨h.2,h.1⟩⟩

private lemma pyramid_union : pyramid = pieceA ∪ pieceB := by
  ext p
  rw [mem_union,mem_pieceA,mem_pieceB]
  constructor
  · intro h
    rcases le_total 0 (U p) with hu | hu <;> rcases le_total 0 (V p) with hv | hv
    · exact Or.inl ⟨h,Or.inl ⟨hu,hv⟩⟩
    · exact Or.inr ⟨h,Or.inr ⟨hu,hv⟩⟩
    · exact Or.inr ⟨h,Or.inl ⟨hu,hv⟩⟩
    · exact Or.inl ⟨h,Or.inr ⟨hu,hv⟩⟩
  · tauto

private lemma small_step {O : Set Space} (ho : IsOpen O) {p : Space} (hp : p ∈ O) (v : Space) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → p+t • v ∈ O := by
  have hc : Continuous (fun t : ℝ => p+t • v) := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 (by simpa using hp)
  exact ⟨r, hr, fun t ht => hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩

private lemma interiors_disjoint : Disjoint (interior pieceA) (interior pieceB) := by
  rw [Set.disjoint_left]
  intro p ha hb
  obtain ⟨r,hr,h⟩ := small_step (isOpen_interior.inter isOpen_interior) ⟨ha,hb⟩ (pt 1 0 0)
  have he (t : ℝ) (ht : |t| < r) : U p + 2*t = 0 ∨ V p + t = 0 := by
    rcases h t ht with ⟨h1,h2⟩
    have h1' := ((mem_pieceA _).mp (interior_subset h1)).2
    have h2' := ((mem_pieceB _).mp (interior_subset h2)).2
    have hu : U (p + t • pt 1 0 0) = U p+2*t := by
      change 2*X (p+t • pt 1 0 0)-Y (p+t • pt 1 0 0) = _
      simp [PiLp.add_apply,PiLp.smul_apply]
      ring
    have hv : V (p + t • pt 1 0 0) = V p+t := by
      change X (p+t • pt 1 0 0)+2*Y (p+t • pt 1 0 0) = _
      simp [PiLp.add_apply,PiLp.smul_apply]
      ring
    simp only [hu,hv] at h1' h2'
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · left; linarith [h1'.1,h2'.1]
    · right; linarith [h1'.2,h2'.2]
    · right; linarith [h1'.2,h2'.2]
    · left; linarith [h1'.1,h2'.1]
  have h0 := he 0 (by simpa using hr)
  have h1 := he (r/2) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := he (r/3) (by rw [abs_of_pos (by linarith)]; linarith)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

private noncomputable def turnLinear : Space →ₗ[ℝ] Space where
  toFun := turn
  map_add' p q := by
    apply xyz_ext <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    apply xyz_ext <;> simp [PiLp.smul_apply] <;> ring

private lemma poly_union {S R : Set Space} (hS : IsPolyhedralSolid S) (hR : IsPolyhedralSolid R) :
    IsPolyhedralSolid (S ∪ R) := by
  classical
  rcases hS with ⟨F,hF,rfl,h1⟩
  rcases hR with ⟨G,_,rfl,h2⟩
  refine ⟨F ∪ G, hF.mono Finset.subset_union_left, ?_, ?_⟩
  · ext p
    simp only [mem_union, mem_iUnion, Finset.mem_union]
    aesop
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact h1 _ hs
    · exact h2 _ hs

private lemma tetra_solid (a b : Space) (h : (interior (tetra a b)).Nonempty) :
    IsPolyhedralSolid (tetra a b) := by
  classical
  refine ⟨{tetraVerts a b}, by simp, ?_, ?_⟩
  · ext p
    simp [tetra]
  · simpa [tetra] using h

private lemma turn_solid {S : Set Space} (h : IsPolyhedralSolid S) :
    IsPolyhedralSolid (turn '' S) := by
  classical
  obtain ⟨F,hne,rfl,hF⟩ := h
  have he (v : Finset Space) :
      turn '' convexHull ℝ (v : Set Space) = convexHull ℝ (↑(v.image turn) : Set Space) := by
    rw [Finset.coe_image]
    exact turnLinear.toAffineMap.image_convexHull _
  refine ⟨F.image (Finset.image turn), hne.image _, ?_, ?_⟩
  · simp only [image_iUnion, he]
    ext p
    simp only [mem_iUnion, Finset.mem_image]
    aesop
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    rw [← he]
    have ht := (hF u hu).image turn
    exact turn.toHomeomorph.image_interior _ ▸ ht

private lemma solid_of_convex_polyhedral {S : Set Space} (hs : Convex ℝ S)
    (hp : IsPolyhedralSolid S) : IsConvexPolytope S := by
  classical
  obtain ⟨F,hne,hS,hF⟩ := hp
  have hsub (v) (hv : v ∈ F) : convexHull ℝ (v : Set Space) ⊆ S := by
    rw [hS]
    intro x hx
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv,hx⟩⟩
  refine ⟨F.biUnion id, ?_, ?_⟩
  · apply Subset.antisymm
    · intro p hp
      rw [hS] at hp
      obtain ⟨v,hv⟩ := mem_iUnion.mp hp
      obtain ⟨hv,hp⟩ := mem_iUnion.mp hv
      exact convexHull_mono (fun x hx => Finset.mem_biUnion.mpr ⟨v,hv,hx⟩) hp
    · apply convexHull_min _ hs
      intro x hx
      obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
      exact hsub v hv (subset_convexHull ℝ _ hx)
  · obtain ⟨v,hv⟩ := hne
    exact (hF v hv).mono (interior_mono (hsub v hv))

private lemma pyramid_example :
    IsConvexPolytope pyramid ∧
      IsPolyhedralSolid pieceA ∧ IsPolyhedralSolid pieceB ∧ IsCut pyramid pieceA pieceB ∧
      Congruent pieceA pieceB := by
  obtain ⟨h1,h2,h3⟩ := tetra_interiors
  have hA : IsPolyhedralSolid pieceA := by
    rw [pieceA, first_tetra, second_tetra, third_tetra]
    exact poly_union (poly_union (tetra_solid _ _ h1) (tetra_solid _ _ h2)) (tetra_solid _ _ h3)
  have hB := turn_solid hA
  exact ⟨solid_of_convex_polyhedral convex_pyramid (pyramid_union ▸ poly_union hA hB),
    hA, hB, ⟨pyramid_union, interiors_disjoint⟩, ⟨turn, rfl⟩⟩

private lemma zero_of_sq {x : ℝ} (h : x^2 = 0) : x = 0 := by
  rcases mul_eq_zero.mp (show x*x = 0 by simpa only [pow_two] using h) with h | h <;> exact h

private lemma dist_sq_coordinates (p q : Space) :
    dist p q ^ 2 = (X p-X q)^2 + (Y p-Y q)^2 + (Z p-Z q)^2 := by
  simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs]
  change |X p-X q|^2 + |Y p-Y q|^2 + |Z p-Z q|^2 = _
  simp [sq_abs]

private def dot (p q : Space) : ℝ := X p*X q + Y p*Y q + Z p*Z q

private lemma iso_affine (e : Space ≃ᵢ Space) :
    ∃ L : Space →ₗ[ℝ] Space, ∀ p, e p = L p + e 0 := by
  let g (p : Space) := e p - e 0
  have hg (p q : Space) : dot (g p) (g q) = dot p q := by
    have h1 := congrArg (fun r : ℝ => r^2) (e.isometry.dist_eq p q)
    have h2 := congrArg (fun r : ℝ => r^2) (e.isometry.dist_eq p 0)
    have h3 := congrArg (fun r : ℝ => r^2) (e.isometry.dist_eq q 0)
    simp only [dist_sq_coordinates, PiLp.zero_apply, sub_zero] at h1 h2 h3
    simp only [g, dot, PiLp.sub_apply]
    linarith only [h1,h2,h3]
  have honto : Function.Surjective g := by
    intro x
    obtain ⟨p,hp⟩ := e.surjective (x+e 0)
    exact ⟨p, by simp [g,hp]⟩
  have hdet (a b : Space) (h : ∀ q, dot a (g q) = dot b (g q)) : a = b := by
    obtain ⟨q,hq⟩ := honto (a-b)
    have he := h q
    rw [hq] at he
    simp only [dot, PiLp.sub_apply] at he
    have hx : (X a-X b)^2 = 0 := by nlinarith only [he,sq_nonneg (X a-X b),sq_nonneg (Y a-Y b),sq_nonneg (Z a-Z b)]
    have hy : (Y a-Y b)^2 = 0 := by nlinarith only [he,sq_nonneg (X a-X b),sq_nonneg (Y a-Y b),sq_nonneg (Z a-Z b)]
    have hz : (Z a-Z b)^2 = 0 := by nlinarith only [he,sq_nonneg (X a-X b),sq_nonneg (Y a-Y b),sq_nonneg (Z a-Z b)]
    exact xyz_ext (sub_eq_zero.mp (zero_of_sq hx)) (sub_eq_zero.mp (zero_of_sq hy))
      (sub_eq_zero.mp (zero_of_sq hz))
  let L : Space →ₗ[ℝ] Space := {
    toFun := g
    map_add' := fun p q => hdet _ _ fun r => by
      rw [hg]
      simp only [dot, PiLp.add_apply]
      have h1 := hg p r
      have h2 := hg q r
      simp only [dot] at h1 h2
      linarith only [h1,h2]
    map_smul' := fun c p => hdet _ _ fun r => by
      rw [hg]
      simp only [RingHom.id_apply,dot, PiLp.smul_apply, smul_eq_mul]
      have h1 := congrArg (fun z : ℝ => c*z) (hg p r)
      simp only [dot] at h1
      linarith only [h1] }
  exact ⟨L,fun p => (sub_add_cancel (e p) (e 0)).symm⟩

private def traceFace (S : Set Space) (f : Space →ₗ[ℝ] ℝ) (b : ℝ) :=
  {p ∈ S | f p = b}

private def Exposure (S F : Set Space) : Prop :=
  ∃ f : Space →ₗ[ℝ] ℝ, ∃ b : ℝ,
    (∀ p ∈ S, f p ≤ b) ∧ (∃ p ∈ S, f p < b) ∧ F = traceFace S f b

private def Facet (S F : Set Space) : Prop :=
  Exposure S F ∧ ∀ G, Exposure S G → F ⊆ G → F = G

private lemma exposure_row {ι : Type*} (L : ι → Space →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (i : ι) (h : ∃ q ∈ region L b, L i q < b i) :
    Exposure (region L b) (traceFace (region L b) (L i) (b i)) :=
  ⟨L i,b i,fun _ hp => hp i,h,rfl⟩

private lemma exposure_in_row {ι : Type*} [Fintype ι] {L : ι → Space →ₗ[ℝ] ℝ}
    {b : ι → ℝ} {F : Set Space} (hne : F.Nonempty) (hf : Exposure (region L b) F) :
    ∃ i, F ⊆ traceFace (region L b) (L i) (b i) := by
  classical
  rcases hf with ⟨f,c,hfc,⟨q,hq,hqf⟩,rfl⟩
  by_contra hex
  have hw (i : ι) : ∃ p ∈ traceFace (region L b) f c, L i p < b i := by
    by_contra! hn
    apply hex
    exact ⟨i, fun p hp => ⟨hp.1, le_antisymm (hp.1 i) (hn p hp)⟩⟩
  have strict_finite (s : Finset ι) :
      ∃ p ∈ traceFace (region L b) f c, ∀ i ∈ s, L i p < b i := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨p,hp⟩ := hne; exact ⟨p,hp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p,⟨hp,hpf⟩,hps⟩ := ih
      obtain ⟨r,⟨hr,hrf⟩,hri⟩ := hw i
      refine ⟨(1/2 : ℝ) • p + (1/2 : ℝ) • r,⟨?_,?_⟩,?_⟩
      · exact convex_region L b hp hr (by norm_num) (by norm_num) (by norm_num)
      · simp only [map_add,map_smul,smul_eq_mul,hpf,hrf]
        ring
      · intro j hj
        simp only [map_add,map_smul,smul_eq_mul]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · linarith [hp j]
        · linarith [hr j,hps j hj]
  obtain ⟨p,⟨hp,hpf⟩,hs⟩ := strict_finite Finset.univ
  obtain ⟨r,hr,hstep⟩ := small_step isOpen_interior
    (strict_mem fun i => hs i (Finset.mem_univ _)) (p-q)
  have hc := hfc _ (interior_subset (hstep (r/2) (by rw [abs_of_pos (by linarith)]; linarith)))
  simp only [map_add,map_smul,map_sub,smul_eq_mul,hpf] at hc
  nlinarith [mul_pos (show 0 < r/2 by linarith) (sub_pos.mpr hqf)]

private lemma facet_in_row {ι : Type*} [Fintype ι] {L : ι → Space →ₗ[ℝ] ℝ}
    {b : ι → ℝ} {F : Set Space} {p : Space}
    (h : Facet (region L b) F) (hp : p ∈ F)
    {q : Space} (hq : ∀ j, L j q < b j) :
    ∃ i, L i p = b i ∧ F = traceFace (region L b) (L i) (b i) := by
  obtain ⟨i,hi⟩ := exposure_in_row ⟨p,hp⟩ h.1
  have hrow : ∃ q ∈ region L b, L i q < b i := ⟨q,fun j => (hq j).le,hq i⟩
  exact ⟨i,(hi hp).2,h.2 _ (exposure_row _ _ _ hrow) hi⟩

private lemma row_facet {ι : Type*} [Fintype ι] {L : ι → Space →ₗ[ℝ] ℝ} {b : ι → ℝ}
    {i : ι} {p q : Space} (hq : ∀ j, L j q < b j)
    (hp : p ∈ region L b) (he : L i p = b i) (hs : ∀ j, j ≠ i → L j p < b j) :
    Facet (region L b) (traceFace (region L b) (L i) (b i)) := by
  refine ⟨exposure_row _ _ _ ⟨q,fun j => (hq j).le,hq i⟩,?_⟩
  intro G hG hsub
  have hpg := hsub (show p ∈ traceFace _ (L i) (b i) from ⟨hp,he⟩)
  obtain ⟨j,hj⟩ := exposure_in_row ⟨p,hpg⟩ hG
  have hij : j = i := by
    by_contra hji
    exact (ne_of_lt (hs j hji)) (hj hpg).2
  subst j
  exact Subset.antisymm hsub hj

private lemma image_exposure (e : Space ≃ᵢ Space) {S F : Set Space} (h : Exposure S F) :
    Exposure (e '' S) (e '' F) := by
  obtain ⟨L,hL⟩ := iso_affine e.symm
  obtain ⟨f,b,hfb,⟨p,hp,hfp⟩,rfl⟩ := h
  have hid (q : Space) : (f.comp L) (e q) = f q - f (e.symm 0) := by
    have hq := congrArg f (hL (e q))
    simp only [e.symm_apply_apply, map_add] at hq
    change f (L (e q)) = _
    linarith
  refine ⟨f.comp L, b - f (e.symm 0), ?_, ⟨e p,⟨p,hp,rfl⟩,?_⟩, ?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    rw [hid]
    linarith [hfb q hq]
  · rw [hid]
    linarith
  · ext x
    constructor
    · rintro ⟨q,⟨hq,hfq⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,by rw [hid,hfq]⟩
    · rintro ⟨⟨q,hq,rfl⟩,he⟩
      exact ⟨q,⟨hq,by change (f.comp L) (e q) = _ at he; rw [hid] at he; linarith⟩,rfl⟩

private lemma undo_image (e : Space ≃ᵢ Space) (S : Set Space) :
    e.symm '' (e '' S) = S := by
  rw [← Set.image_comp]
  simp [Function.comp_def]

private lemma image_facet (e : Space ≃ᵢ Space) {S F : Set Space} (h : Facet S F) :
    Facet (e '' S) (e '' F) := by
  refine ⟨image_exposure e h.1,?_⟩
  intro G hG hs
  have hG' := image_exposure e.symm hG
  rw [undo_image] at hG'
  have hsub := Set.image_mono (f := e.symm) hs
  rw [undo_image] at hsub
  have he := h.2 _ hG' hsub
  rw [he]
  simpa using undo_image e.symm G

private lemma interior_dense {S : Set Space} (hS : Convex ℝ S) (hne : (interior S).Nonempty) :
    closure (interior S) = closure S := by
  apply Subset.antisymm (closure_mono interior_subset)
  apply closure_minimal _ isClosed_closure
  intro q hq
  obtain ⟨p,hp⟩ := hne
  exact closure_mono (hS.openSegment_interior_self_subset_interior hp hq)
    (segment_subset_closure_openSegment (right_mem_segment ℝ p q))

private lemma half_closed {P S R : Set Space} {f : Space →ₗ[ℝ] ℝ} {c : ℝ}
    (hP : Convex ℝ P) (hu : P = S ∪ R) (hS : IsClosed S)
    (hsl : ∀ p ∈ S, f p ≤ c) (hrr : ∀ p ∈ R, c ≤ f p)
    (hne : ∃ p ∈ S, f p < c) : S = P ∩ {p | f p ≤ c} := by
  apply Subset.antisymm
  · intro p hp
    exact ⟨hu.symm ▸ Or.inl hp,hsl p hp⟩
  · rintro q ⟨hq,hqc⟩
    obtain ⟨p,hp,hpc⟩ := hne
    have hpP : p ∈ P := hu.symm ▸ Or.inl hp
    have hi : openSegment ℝ p q ⊆ S := by
      intro x hx
      have hxP := hP.openSegment_subset hpP hq hx
      rw [hu] at hxP
      refine hxP.resolve_right ?_
      intro hxr
      obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
      have hge := hrr _ hxr
      simp only [map_add,map_smul,smul_eq_mul] at hge
      change f q ≤ c at hqc
      nlinarith only [hge, congrArg (fun x : ℝ => x*c) hab,
        mul_pos ha (sub_pos.mpr hpc),mul_nonneg hb.le (sub_nonneg.mpr hqc)]
    exact hS.closure_eq ▸ closure_mono hi
      (segment_subset_closure_openSegment (right_mem_segment ℝ p q))

private lemma convex_cut_closures {P A B : Set Space} (hP : Convex ℝ P) (hPc : IsClosed P)
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty) (hcut : IsCut P A B) :
    ∃ f : Space →ₗ[ℝ] ℝ, ∃ c : ℝ,
      closure A = P ∩ {p | f p ≤ c} ∧ closure B = P ∩ {p | c ≤ f p} ∧
      (∃ p ∈ interior A, f p < c) ∧ (∃ p ∈ interior B, c < f p) := by
  obtain ⟨g,c,h1,h2⟩ := geometric_hahn_banach_open_open hA.interior isOpen_interior
    hB.interior isOpen_interior hcut.2
  let f := g.toLinearMap
  have ha : ∀ p ∈ closure A, f p ≤ c := by
    rw [← interior_dense hA hAi]
    exact closure_minimal (fun p hp => (h1 p hp).le) (isClosed_le g.continuous continuous_const)
  have hb : ∀ p ∈ closure B, c ≤ f p := by
    rw [← interior_dense hB hBi]
    exact closure_minimal (fun p hp => (h2 p hp).le) (isClosed_le continuous_const g.continuous)
  have hu : P = closure A ∪ closure B := by rw [← closure_union, ← hcut.1,hPc.closure_eq]
  obtain ⟨p,hp⟩ := hAi
  obtain ⟨q,hq⟩ := hBi
  have ha' : ∃ p ∈ closure A, f p < c := ⟨p,subset_closure (interior_subset hp),h1 p hp⟩
  have hb' : ∃ q ∈ closure B, (-f) q < -c :=
    ⟨q,subset_closure (interior_subset hq),by simp; exact h2 q hq⟩
  refine ⟨f,c,half_closed hP hu isClosed_closure ha hb ha', ?_, ⟨p,hp,h1 p hp⟩,⟨q,hq,h2 q hq⟩⟩
  have h := half_closed (f := -f) (c := -c) hP (hu.trans (union_comm _ _)) isClosed_closure
    (by simpa using hb) (by simpa using ha) hb'
  simpa using h

private noncomputable def cutRows (f : Space →ₗ[ℝ] ℝ) : Fin 7 → Space →ₗ[ℝ] ℝ :=
  Fin.cases f rows
private def cutBounds (c : ℝ) : Fin 7 → ℝ := Fin.cases c bounds
private abbrev half (f : Space →ₗ[ℝ] ℝ) (c : ℝ) := region (cutRows f) (cutBounds c)

private lemma half_eq (f : Space →ₗ[ℝ] ℝ) (c : ℝ) :
    half f c = pyramid ∩ {p | f p ≤ c} := by
  ext p
  rw [pyramid_region]
  change (∀ i, cutRows f i p ≤ cutBounds c i) ↔ (∀ j, rows j p ≤ bounds j) ∧ f p ≤ c
  rw [Fin.forall_fin_succ]
  exact and_comm

private lemma half_subset (f : Space →ₗ[ℝ] ℝ) (c : ℝ) : half f c ⊆ pyramid := by
  rw [half_eq]
  exact inter_subset_left

private lemma strict_pyramid : ∀ j, rows j (pt 0 0 5) < bounds j := by
  intro j
  fin_cases j <;> norm_num [rows,bounds,nsmul_eq_mul]

private lemma pyramid_interior_rows {p : Space} (hp : p ∈ interior pyramid) :
    ∀ j, rows j p < bounds j := by
  intro j
  have hp' : p ∈ region rows bounds := pyramid_region ▸ interior_subset hp
  by_contra! h
  have hEq := le_antisymm (hp' j) h
  obtain ⟨r,hr,hstep⟩ := small_step isOpen_interior hp (p-pt 0 0 5)
  have hc : p+(r/2) • (p-pt 0 0 5) ∈ region rows bounds :=
    pyramid_region ▸ interior_subset (hstep (r/2) (by rw [abs_of_pos (by linarith)]; linarith))
  have hi := hc j
  simp only [map_add,map_smul,map_sub,smul_eq_mul,hEq] at hi
  nlinarith only [hi,mul_pos (show 0 < r/2 by linarith) (sub_pos.mpr (strict_pyramid j))]

private noncomputable def sideSample : Fin 5 → Space :=
  ![pt (-1) 0 5, pt 1 (-3/4) 5, pt 0 (-1) 5, pt 0 (5/6) 5, pt (5/6) 0 5]

private lemma side_sample_eq (i : Fin 5) : rows i.succ (sideSample i) = 0 := by
  have go (k : Fin 5) (j : Fin 6) (h : j = k.succ) : rows j (sideSample k) = 0 := by
    fin_cases k <;> fin_cases j <;> norm_num [Fin.succ,rows,sideSample,nsmul_eq_mul] at *
  exact go i i.succ rfl

private lemma side_sample_lt (i : Fin 5) (j : Fin 6) (h : j ≠ i.succ) :
    rows j (sideSample i) < bounds j := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | norm_num [rows,bounds,sideSample,nsmul_eq_mul]

private lemma side_bound (i : Fin 5) : bounds i.succ = 0 := by
  fin_cases i <;> rfl

private lemma bound_nonneg (j : Fin 6) : 0 ≤ bounds j := by
  fin_cases j <;> norm_num [bounds]

private lemma side_witness (f : Space →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) (i : Fin 5) :
    ∃ p ∈ half f c, cutRows f i.succ.succ p = cutBounds c i.succ.succ ∧
      ∀ j, j ≠ i.succ.succ → cutRows f j p < cutBounds c j := by
  obtain ⟨r,hr,hstep⟩ := small_step (isOpen_lt f.continuous_of_finiteDimensional continuous_const)
    (p := 0) (by simpa using hc) (sideSample i)
  let t := min r 1 / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t < r := by dsimp [t]; linarith [min_le_left r 1]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [min_le_right r 1]
  have hn : f (t • sideSample i) < c := by
    simpa using hstep t (by rwa [abs_of_pos ht])
  have he : cutRows f i.succ.succ (t • sideSample i) = cutBounds c i.succ.succ := by
    change rows i.succ (t • sideSample i) = bounds i.succ
    simp [side_sample_eq,side_bound]
  have hstrict (j : Fin 7) (hj : j ≠ i.succ.succ) :
      cutRows f j (t • sideSample i) < cutBounds c j := by
    refine Fin.cases ?_ (fun k => ?_) j hj
    · exact fun _ => hn
    · intro hk
      have hk' : k ≠ i.succ := fun h => hk (congrArg Fin.succ h)
      change rows k (t • sideSample i) < bounds k
      simp only [map_smul,smul_eq_mul]
      exact (mul_lt_mul_of_pos_left (side_sample_lt i k hk') ht).trans_le
        (mul_le_of_le_one_left (bound_nonneg k) ht1)
  exact ⟨t • sideSample i, fun j => by
    by_cases hj : j = i.succ.succ
    · subst j; exact he.le
    · exact (hstrict j hj).le,he,hstrict⟩

private lemma nonneg_height {p : Space} (hp : p ∈ pyramid) : 0 ≤ T p := by
  rcases hp with ⟨_,h1,h2,_,_,_⟩
  linarith

private lemma nonzero_height {p : Space} (hp : p ∈ pyramid) (hne : p ≠ 0) : 0 < T p := by
  refine lt_of_le_of_ne (nonneg_height hp) (Ne.symm ?_)
  intro ht
  apply hne
  have hy := upperY hp
  rcases hp with ⟨_,h1,h2,h3,_,_⟩
  exact xyz_ext (by change X p = 0; linarith) (by change Y p = 0; linarith)
    (by change Z p = 0; change Z p / 10 = 0 at ht; linarith only [ht])

private lemma few_rows {p : Space} {f : Space →ₗ[ℝ] ℝ} {c : ℝ}
    (hp : p ∈ pyramid) (hne : p ≠ 0) :
    ∃ I : Finset (Fin 7), I.card ≤ 4 ∧
      ∀ j, cutRows f j p = cutBounds c j → j ∈ I := by
  classical
  have ht := nonzero_height hp hne
  have hy' := upperY hp
  rcases hp with ⟨_,hl,hr,hb,htl,htr⟩
  have go (I : Finset (Fin 7)) (hcard : I.card ≤ 4)
      (h0 : (0 : Fin 7) ∈ I) (h1 : (1 : Fin 7) ∈ I)
      (h2 : -X p = 2*T p → (2 : Fin 7) ∈ I)
      (h3 : X p = 2*T p → (3 : Fin 7) ∈ I)
      (h4 : -Y p = 2*T p → (4 : Fin 7) ∈ I)
      (h5 : 3*Y p-X p = 5*T p → (5 : Fin 7) ∈ I)
      (h6 : 3*X p+Y p = 5*T p → (6 : Fin 7) ∈ I) :
      ∃ I : Finset (Fin 7), I.card ≤ 4 ∧
        ∀ j, cutRows f j p = cutBounds c j → j ∈ I := by
    refine ⟨I,hcard,?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact h1
    all_goals
      first | apply h2 | apply h3 | apply h4 | apply h5 | apply h6
      norm_num [cutRows,cutBounds,rows,bounds,nsmul_eq_mul] at hj
      linarith
  by_cases hL : -X p = 2*T p
  · by_cases hB : -Y p = 2*T p
    · refine go {0,1,2,4} (by decide) (by decide) (by decide) (fun _ => by decide)
        (by intro h; exfalso; linarith) (fun _ => by decide) (by intro h; exfalso; linarith)
        (by intro h; exfalso; linarith)
    · refine go {0,1,2,5} (by decide) (by decide) (by decide) (fun _ => by decide)
        (by intro h; exfalso; linarith) (fun h => False.elim (hB h)) (fun _ => by decide)
        (by intro h; exfalso; linarith)
  · by_cases hR : X p = 2*T p
    · by_cases hB : -Y p = 2*T p
      · refine go {0,1,3,4} (by decide) (by decide) (by decide) (fun h => False.elim (hL h))
          (fun _ => by decide) (fun _ => by decide) (by intro h; exfalso; linarith)
          (by intro h; exfalso; linarith)
      · refine go {0,1,3,6} (by decide) (by decide) (by decide) (fun h => False.elim (hL h))
          (fun _ => by decide) (fun h => False.elim (hB h)) (by intro h; exfalso; linarith)
          (fun _ => by decide)
    · by_cases hB : -Y p = 2*T p
      · refine go {0,1,4} (by decide) (by decide) (by decide) (fun h => False.elim (hL h))
          (fun h => False.elim (hR h)) (fun _ => by decide) (by intro h; exfalso; linarith)
          (by intro h; exfalso; linarith)
      · refine go {0,1,5,6} (by decide) (by decide) (by decide) (fun h => False.elim (hL h))
          (fun h => False.elim (hR h)) (fun h => False.elim (hB h)) (fun _ => by decide)
          (fun _ => by decide)

private lemma zero_lt_cut_impossible {f : Space →ₗ[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (e : Space ≃ᵢ Space) (he : e '' half f c = half (-f) (-c))
    {a b : Space} (ha : ∀ j, cutRows f j a < cutBounds c j)
    (hb : ∀ j, cutRows (-f) j b < cutBounds (-c) j) : False := by
  classical
  have h0 : (0 : Space) ∈ half f c := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change f 0 ≤ c; simpa using hc.le
    · simpa only [cutRows,cutBounds,Fin.cases_succ,map_zero] using bound_nonneg k
  have hE : e 0 ∈ half (-f) (-c) := he ▸ ⟨0,h0,rfl⟩
  have hne : e 0 ≠ 0 := by
    intro hz
    have hh := hE (0 : Fin 7)
    change (-f) (e 0) ≤ -c at hh
    rw [hz,map_zero] at hh
    linarith
  let F (i : Fin 5) := traceFace (half f c) (cutRows f i.succ.succ) (cutBounds c i.succ.succ)
  have hfaces (i : Fin 5) : Facet (half f c) (F i) := by
    obtain ⟨p,hp,hEq,hStrict⟩ := side_witness f hc i
    exact row_facet ha hp hEq hStrict
  have hF0 (i : Fin 5) : (0 : Space) ∈ F i := by
    refine ⟨h0,?_⟩
    change rows i.succ 0 = bounds i.succ
    simp [side_bound]
  have hFinj : Function.Injective F := by
    intro i j hij
    by_contra hn
    obtain ⟨p,hp,hEq,hStrict⟩ := side_witness f hc i
    have hpi : p ∈ F i := ⟨hp,hEq⟩
    have hpj : p ∈ F j := hij ▸ hpi
    have hn' : j.succ.succ ≠ i.succ.succ := by
      intro hh
      exact hn (Fin.succ_injective _ (Fin.succ_injective _ hh)).symm
    exact (hStrict _ hn').ne hpj.2
  obtain ⟨I,hI,hsmall⟩ := few_rows (half_subset _ _ hE) hne
  have hex (i : Fin 5) : ∃ j ∈ I, e '' F i =
      traceFace (half (-f) (-c)) (cutRows (-f) j) (cutBounds (-c) j) := by
    have hfi := image_facet e (hfaces i)
    rw [he] at hfi
    obtain ⟨j,hj,hje⟩ := facet_in_row hfi ⟨0,hF0 i,rfl⟩ hb
    exact ⟨j,hsmall j hj,hje⟩
  choose pick hmem heq using hex
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 5))) (t := I) pick
    (fun i _ => hmem i) (fun i _ j _ hij => by
      apply hFinj
      have hh : e '' F i = e '' F j := by
        calc
          _ = traceFace (half (-f) (-c)) (cutRows (-f) (pick i)) (cutBounds (-c) (pick i)) := heq i
          _ = traceFace (half (-f) (-c)) (cutRows (-f) (pick j)) (cutBounds (-c) (pick j)) := by rw [hij]
          _ = _ := (heq j).symm
      have hh' := congrArg (fun S : Set Space => e.symm '' S) hh
      simpa only [undo_image] using hh')
  have : 5 ≤ I.card := by simpa using hcard
  omega

private lemma apex_forced {f : Space →ₗ[ℝ] ℝ} {c : ℝ}
    (e : Space ≃ᵢ Space) (he : e '' half f c = half (-f) (-c))
    {a b : Space} (ha : ∀ j, cutRows f j a < cutBounds c j)
    (hb : ∀ j, cutRows (-f) j b < cutBounds (-c) j) : c = 0 := by
  rcases lt_trichotomy c 0 with hn | hz | hp
  · exfalso
    refine zero_lt_cut_impossible (f := -f) (c := -c) (by linarith) e.symm (a := b) (b := a) ?_ hb ?_
    · have h := congrArg (fun S : Set Space => e.symm '' S) he
      change e.symm '' (e '' half f c) = _ at h
      rw [undo_image] at h
      simpa only [neg_neg] using h.symm
    · simpa only [neg_neg] using ha
  · exact hz
  · exact False.elim (zero_lt_cut_impossible hp e he ha hb)

private def baseOf (S : Set Space) : Set Space := {p ∈ S | T p = 1}

private lemma half_scale {f : Space →ₗ[ℝ] ℝ} {p : Space} (hp : p ∈ half f 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t*T p ≤ 1) : t • p ∈ half f 0 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hh := hp (0 : Fin 7)
    change f p ≤ 0 at hh
    change f (t • p) ≤ 0
    simpa only [map_smul,smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ht hh
  · refine Fin.cases ?_ (fun k => ?_) j
    · change tx (t • p) ≤ 1
      simpa only [map_smul,smul_eq_mul,tx_app] using ht'
    · have hh := hp k.succ.succ
      change rows k.succ p ≤ bounds k.succ at hh
      change rows k.succ (t • p) ≤ bounds k.succ
      rw [side_bound] at hh ⊢
      simpa only [map_smul,smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ht hh

private lemma half_base_normalize {f : Space →ₗ[ℝ] ℝ} {p : Space} (hp : p ∈ half f 0)
    (ht : 0 < T p) : (T p)⁻¹ • p ∈ baseOf (half f 0) := by
  have he : (T p)⁻¹ * T p = 1 := inv_mul_cancel₀ ht.ne'
  exact ⟨half_scale hp (inv_nonneg.mpr ht.le) he.le,
    by change Z ((T p)⁻¹ • p) / 10 = 1
       simp only [PiLp.smul_apply,smul_eq_mul]
       dsimp only [T] at he ⊢
       linear_combination he⟩

private def MidExtreme (S : Set Space) (p : Space) : Prop :=
  p ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, (1/2 : ℝ) • (x+y) = p → x = y

private lemma mid_image {S : Set Space} {p : Space} (e : Space ≃ᵢ Space)
    (hp : MidExtreme S p) : MidExtreme (e '' S) (e p) := by
  obtain ⟨L,hL⟩ := iso_affine e
  refine ⟨⟨p,hp.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  have hm : e ((1/2 : ℝ) • (x+y)) = (1/2 : ℝ) • (e x+e y) := by
    rw [hL _,hL x,hL y,map_smul,map_add]
    module
  exact congrArg e (hp.2 x hx y hy (e.injective (hm.trans h)))

private lemma at_zero_half (f : Space →ₗ[ℝ] ℝ) : (0 : Space) ∈ half f 0 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change f 0 ≤ 0; simp
  · simpa only [cutRows,cutBounds,Fin.cases_succ,map_zero] using bound_nonneg j

private lemma mid_zero (f : Space →ₗ[ℝ] ℝ) : MidExtreme (half f 0) 0 := by
  refine ⟨at_zero_half f,?_⟩
  intro x hx y hy he
  have ht := congrArg (coord 2) he
  simp only [map_smul,map_add,map_zero,coord_app,smul_eq_mul] at ht
  have hxz := nonneg_height (half_subset _ _ hx)
  have hyz := nonneg_height (half_subset _ _ hy)
  by_contra hn
  by_cases h : x = 0
  · have h' := nonzero_height (half_subset _ _ hy) (fun h' => hn (h.trans h'.symm))
    rw [h] at ht
    change (1/2 : ℝ)*(0+Z y) = 0 at ht
    dsimp only [T] at h'
    linarith only [ht,h']
  · have hh := nonzero_height (half_subset _ _ hx) h
    dsimp only [T] at hh hyz
    linarith only [ht,hh,hyz]

private lemma mid_at_base {f : Space →ₗ[ℝ] ℝ} {p : Space}
    (hp : MidExtreme (half f 0) p) : p = 0 ∨ T p = 1 := by
  by_cases hz : p = 0
  · exact Or.inl hz
  · right
    have ht := nonzero_height (half_subset _ _ hp.1) hz
    have h1 : T p ≤ 1 := (half_subset f 0 hp.1).1
    by_contra hn
    have hlt : T p < 1 := lt_of_le_of_ne h1 hn
    let d := (1-T p)/2
    have hd : 0 < d := by dsimp [d]; linarith
    have hd1 : d < 1 := by dsimp [d]; linarith
    have hminus := half_scale hp.1 (t := 1-d) (by linarith)
      (by nlinarith only [h1, mul_nonneg hd.le ht.le])
    have hplus := half_scale hp.1 (t := 1+d) (by linarith)
      (by nlinarith only [h1, mul_nonneg hd.le (sub_nonneg.mpr h1), show d=(1-T p)/2 from rfl])
    have he := hp.2 _ hminus _ hplus (by module)
    have hz' := congrArg (coord 2) he
    simp only [map_smul,coord_app,smul_eq_mul] at hz'
    have hzpos : 0 < Z p := by dsimp only [T] at ht; linarith only [ht]
    nlinarith only [hz',mul_pos hd hzpos]

private lemma mid_base_to_half {f : Space →ₗ[ℝ] ℝ} {p : Space}
    (hp : MidExtreme (baseOf (half f 0)) p) : MidExtreme (half f 0) p := by
  refine ⟨hp.1.1,?_⟩
  intro x hx y hy he
  have hxt : T x ≤ 1 := (half_subset f 0 hx).1
  have hyt : T y ≤ 1 := (half_subset f 0 hy).1
  have hpt : T p = 1 := hp.1.2
  dsimp only [T] at hxt hyt hpt
  have ht := congrArg (coord 2) he
  simp only [map_smul,map_add,coord_app,smul_eq_mul] at ht
  have hxt' : T x = 1 := by dsimp only [T]; linarith only [hxt,hyt,hpt,ht]
  have hyt' : T y = 1 := by dsimp only [T]; linarith only [hxt,hyt,hpt,ht]
  exact hp.2 x ⟨hx,hxt'⟩ y ⟨hy,hyt'⟩ he

private lemma base_compact (hP : IsCompact pyramid) (f : Space →ₗ[ℝ] ℝ) :
    IsCompact (baseOf (half f 0)) := by
  have hs : IsClosed (baseOf (half f 0)) := by
    apply IsClosed.inter (closed_region _ _)
    have h : Continuous T := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).div_const 10
    exact isClosed_eq h continuous_const
  exact hP.of_isClosed_subset hs (fun _ hp => half_subset _ _ hp.1)

private lemma base_two {f : Space →ₗ[ℝ] ℝ} {a : Space}
    (ha : ∀ i, cutRows f i a < cutBounds 0 i) :
    ∃ p ∈ baseOf (half f 0), ∃ q ∈ baseOf (half f 0), p ≠ q := by
  have hai := strict_mem ha
  have hs : a ∈ half f 0 := interior_subset hai
  obtain ⟨r,hr,hstep⟩ := small_step isOpen_interior hai (pt 1 0 0)
  let a' := a+(r/2) • pt 1 0 0
  have ha' : a' ∈ half f 0 := interior_subset (hstep (r/2) (by rw [abs_of_pos (by linarith)]; linarith))
  have hz : T a' = T a := by
    change Z (a+(r/2) • pt 1 0 0)/10 = _
    simp [PiLp.add_apply,PiLp.smul_apply]
  have hne : a ≠ a' := by
    intro he
    have hh := congrArg (coord 0) he
    simp [a',PiLp.add_apply,PiLp.smul_apply] at hh
    linarith
  have ht : 0 < T a := by
    have hne0 : a ≠ 0 := by
      intro he
      have hh := ha (0 : Fin 7)
      change f a < 0 at hh
      simp [he] at hh
    exact nonzero_height (half_subset _ _ hs) hne0
  refine ⟨_,half_base_normalize hs ht,_,half_base_normalize ha' (hz ▸ ht),?_⟩
  rw [hz]
  exact fun he => hne (smul_right_injective Space (inv_ne_zero ht.ne') he)

private lemma farthest_mid {S : Set Space} (hS : IsCompact S) (hne : S.Nonempty) (o : Space) :
    ∃ p, MidExtreme S p ∧ ∀ q ∈ S, dist q o ^ 2 ≤ dist p o ^ 2 := by
  obtain ⟨p,hp,hmax⟩ := hS.exists_isMaxOn hne (((continuous_id.dist continuous_const).pow 2).continuousOn)
  refine ⟨p,⟨hp,?_⟩,fun q hq => hmax hq⟩
  intro x hx y hy hxy
  have h1 := hmax hx
  have h2 := hmax hy
  change dist x o ^ 2 ≤ dist p o ^ 2 at h1
  change dist y o ^ 2 ≤ dist p o ^ 2 at h2
  rw [← hxy] at h1 h2
  simp only [dist_sq_coordinates,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] at h1 h2
  have hsx := sq_nonneg (X x-X y)
  have hsy := sq_nonneg (Y x-Y y)
  have hsz := sq_nonneg (Z x-Z y)
  exact xyz_ext
    (sub_eq_zero.mp (zero_of_sq (show (X x-X y)^2 = 0 by nlinarith only [h1,h2,hsx,hsy,hsz])))
    (sub_eq_zero.mp (zero_of_sq (show (Y x-Y y)^2 = 0 by nlinarith only [h1,h2,hsx,hsy,hsz])))
    (sub_eq_zero.mp (zero_of_sq (show (Z x-Z y)^2 = 0 by nlinarith only [h1,h2,hsx,hsy,hsz])))

private lemma two_base_extreme (hP : IsCompact pyramid) {f : Space →ₗ[ℝ] ℝ} {a : Space}
    (ha : ∀ i, cutRows f i a < cutBounds 0 i) :
    ∃ p ∈ baseOf (half f 0), ∃ q ∈ baseOf (half f 0),
      p ≠ q ∧ MidExtreme (half f 0) p ∧ MidExtreme (half f 0) q := by
  obtain ⟨x,hx,y,hy,hxy⟩ := base_two ha
  have comp := base_compact hP f
  obtain ⟨p,hp,_⟩ := farthest_mid comp ⟨x,hx⟩ 0
  obtain ⟨q,hq,hmax⟩ := farthest_mid comp ⟨x,hx⟩ p
  refine ⟨p,hp.1,q,hq.1,?_,mid_base_to_half hp,mid_base_to_half hq⟩
  intro he
  have hxx := hmax x hx
  have hyy := hmax y hy
  rw [← he,dist_self] at hxx hyy
  norm_num at hxx hyy
  exact hxy (hxx.trans hyy.symm)

private lemma wide_below {p q : Space} (hp : p ∈ pyramid) (hq : q ∈ pyramid)
    (hpt : T p = 1) (hqt : T q = 1) : dist p q ^ 2 < 100 := by
  have hpY := upperY hp
  have hqY := upperY hq
  rcases hp with ⟨_,hpx1,hpx2,hpy,_,_⟩
  rcases hq with ⟨_,hqx1,hqx2,hqy,_,_⟩
  have hx : (X p-X q)^2 ≤ 16 := by
    have h1 : 0 ≤ 4-(X p-X q) := by linarith
    have h2 : 0 ≤ 4+(X p-X q) := by linarith
    nlinarith only [mul_nonneg h1 h2]
  have hy : (Y p-Y q)^2 ≤ 16 := by
    have h1 : 0 ≤ 4-(Y p-Y q) := by linarith
    have h2 : 0 ≤ 4+(Y p-Y q) := by linarith
    nlinarith only [mul_nonneg h1 h2]
  have hz : Z p = Z q := by dsimp only [T] at hpt hqt; linarith only [hpt,hqt]
  rw [dist_sq_coordinates,hz,sub_self]
  linarith

private lemma apex_dist {p : Space} (h : T p = 1) : 100 ≤ dist p 0 ^ 2 := by
  have hz : Z p = 10 := by dsimp only [T] at h; linarith only [h]
  rw [dist_sq_coordinates]
  simp only [PiLp.zero_apply,sub_zero,hz]
  nlinarith only [sq_nonneg (X p),sq_nonneg (Y p)]

private lemma apex_fixed (hP : IsCompact pyramid) {f : Space →ₗ[ℝ] ℝ}
    (e : Space ≃ᵢ Space) (he : e '' half f 0 = half (-f) 0)
    {a : Space} (ha : ∀ i, cutRows f i a < cutBounds 0 i) : e 0 = 0 := by
  have hz := mid_image e (mid_zero f)
  rw [he] at hz
  rcases mid_at_base hz with h | h
  · exact h
  · obtain ⟨p,hp,q,hq,hne,hpe,hqe⟩ := two_base_extreme hP ha
    have hpe' := mid_image e hpe
    have hqe' := mid_image e hqe
    rw [he] at hpe' hqe'
    have hnot (x : Space) (hx : x ∈ baseOf (half f 0))
        (hx' : MidExtreme (half (-f) 0) (e x)) : e x = 0 := by
      rcases mid_at_base hx' with h0 | h1
      · exact h0
      · have hd := wide_below (half_subset _ _ hx'.1) (half_subset _ _ hz.1) h1 h
        rw [e.isometry.dist_eq] at hd
        exact False.elim ((not_lt_of_ge (apex_dist hx.2)) hd)
    exact False.elim (hne (e.injective ((hnot p hp hpe').trans (hnot q hq hqe').symm)))

private lemma preserves_height {f : Space →ₗ[ℝ] ℝ} (e : Space ≃ᵢ Space)
    (he : e '' half f 0 = half (-f) 0) (L : Space →ₗ[ℝ] Space) (hL : ∀ p, e p = L p)
    {a : Space} (ha : ∀ i, cutRows f i a < cutBounds 0 i) :
    ∀ p, Z (e p) = Z p := by
  have hb (p : Space) (hp : p ∈ baseOf (half f 0)) : T (e p) = 1 := by
    have hep : e p ∈ half (-f) 0 := he ▸ ⟨p,hp.1,rfl⟩
    have hn0 : e p ≠ 0 := by
      intro hn
      have hz : e 0 = 0 := by rw [hL,map_zero]
      have h := e.injective (hn.trans hz.symm)
      have ht := hp.2
      rw [h] at ht
      norm_num [T,PiLp.zero_apply] at ht
    have ht := nonzero_height (half_subset _ _ hep) hn0
    have hh := half_base_normalize hep ht
    obtain ⟨q,hq,heq⟩ := (he.symm ▸ hh.1 : (T (e p))⁻¹ • e p ∈ e '' half f 0)
    have hqeq : q = (T (e p))⁻¹ • p := by
      apply e.injective
      rwa [hL ((T (e p))⁻¹ • p),map_smul,← hL p]
    have hqt : T q ≤ 1 := (half_subset f 0 hq).1
    have hpinv : (T (e p))⁻¹ ≤ 1 := by
      have hh' : T q = (T (e p))⁻¹ * T p := by
        rw [hqeq]
        change Z ((T (e p))⁻¹ • p)/10 = _
        simp [PiLp.smul_apply]
        ring
      rw [hh',hp.2,mul_one] at hqt
      exact hqt
    have htep : T (e p) ≤ 1 := (half_subset (-f) 0 hep).1
    have hm := inv_mul_cancel₀ ht.ne'
    nlinarith only [htep,hm,mul_nonneg (sub_nonneg.mpr hpinv) ht.le]
  have hsub (p : Space) (hp : p ∈ half f 0) : Z (e p) = Z p := by
    by_cases hz : p = 0
    · simp [hz,hL]
    have ht := nonzero_height (half_subset _ _ hp) hz
    have hh := hb _ (half_base_normalize hp ht)
    rw [hL,map_smul,← hL p] at hh
    change Z ((T p)⁻¹ • e p)/10 = 1 at hh
    simp only [PiLp.smul_apply,smul_eq_mul] at hh
    have ht' := inv_mul_cancel₀ ht.ne'
    have hprod : (T p)⁻¹ * Z (e p) = (T p)⁻¹ * Z p := by
      dsimp only [T] at hh ht' ⊢
      linarith only [hh,ht']
    exact mul_left_cancel₀ (inv_ne_zero ht.ne') hprod
  intro p
  have hai := strict_mem ha
  obtain ⟨r,hr,hstep⟩ := small_step isOpen_interior hai p
  have hp := hsub _ (interior_subset (hstep (r/2) (by rw [abs_of_pos (by linarith)]; linarith)))
  have hb' := hsub a (interior_subset hai)
  rw [hL,map_add,map_smul] at hp
  rw [← hL a,← hL p] at hp
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hb'] at hp
  have hh := (mul_eq_zero.mp (show (r/2)*(Z (e p)-Z p)=0 by linarith only [hp])).resolve_left
    (by linarith)
  exact sub_eq_zero.mp hh

private def H1 : Space := pt 2 (-2) 0
private def H2 : Space := pt (-2) (-2) 0
private def lowRight : Space := pt 2 (-2) 10
private def axisPt : Space := pt 0 0 5

private lemma horizontal_basis (p : Space) :
    p = ((X p-Y p)/4) • H1 + ((-X p-Y p)/4) • H2 + (T p) • baseMid := by
  apply xyz_ext <;> simp [H1,H2,baseMid,PiLp.add_apply,PiLp.smul_apply] <;> ring

private lemma zaxis_fixed (e : Space ≃ᵢ Space) (hz : e 0 = 0)
    (hZ : ∀ p, Z (e p) = Z p) (z : ℝ) : e (pt 0 0 z) = pt 0 0 z := by
  have hh := congrArg (fun r : ℝ => r^2) (e.isometry.dist_eq (pt 0 0 z) 0)
  rw [hz,dist_sq_coordinates,dist_sq_coordinates] at hh
  simp only [PiLp.zero_apply,sub_zero,hZ,xp,yp,zp] at hh
  exact xyz_ext
    (zero_of_sq (by nlinarith only [hh,sq_nonneg (X (e (pt 0 0 z))),sq_nonneg (Y (e (pt 0 0 z)))]))
    (zero_of_sq (by nlinarith only [hh,sq_nonneg (X (e (pt 0 0 z))),sq_nonneg (Y (e (pt 0 0 z)))]))
    (hZ _)

private lemma base_contact {p : Space} (hp : p ∈ pyramid) (hZ : Z p = 10)
    (hn : dist p 0 ^ 2 = 108) : p = lowRight ∨ p = corner := by
  have hT : T p = 1 := by change Z p/10 = 1; rw [hZ]; norm_num
  have hY := upperY hp
  rcases hp with ⟨_,hx1,hx2,hy1,hL,hR⟩
  have hx : (X p)^2 ≤ 4 := by
    have h1 : 0 ≤ 2-X p := by linarith
    have h2 : 0 ≤ 2+X p := by linarith
    nlinarith only [mul_nonneg h1 h2]
  have hy : (Y p)^2 ≤ 4 := by
    have h1 : 0 ≤ 2-Y p := by linarith
    have h2 : 0 ≤ 2+Y p := by linarith
    nlinarith only [mul_nonneg h1 h2]
  rw [dist_sq_coordinates] at hn
  simp only [PiLp.zero_apply,sub_zero,hZ] at hn
  have hxe : (X p-2)*(X p+2) = 0 := by nlinarith only [hx,hy,hn]
  have hye : (Y p-2)*(Y p+2) = 0 := by nlinarith only [hx,hy,hn]
  rcases mul_eq_zero.mp hxe with hxp | hxp <;> rcases mul_eq_zero.mp hye with hyp | hyp
  · exfalso; linarith
  · exact Or.inl (xyz_ext (by simp [lowRight]; linarith) (by simp [lowRight]; linarith) hZ)
  · exfalso; linarith
  · exact Or.inr (xyz_ext (by simp [corner]; linarith) (by simp [corner]; linarith) hZ)

private lemma horizontal_image_pair (e : Space ≃ᵢ Space) (hz : e 0 = 0)
    (hZ : ∀ p, Z (e p) = Z p) (h : e H2 = H2 ∨ e H2 = H1) :
    (e H2 = H2 ∧ (e H1 = H1 ∨ e H1 = -H1)) ∨
      (e H2 = H1 ∧ (e H1 = H2 ∨ e H1 = -H2)) := by
  have h1 := congrArg (fun r : ℝ => r^2) (e.isometry.dist_eq H1 0)
  have h12 := congrArg (fun r : ℝ => r^2) (e.isometry.dist_eq H1 H2)
  rw [hz,dist_sq_coordinates,dist_sq_coordinates] at h1
  have hx1 : X H1 = 2 := rfl
  have hy1 : Y H1 = -2 := rfl
  have hz1 : Z H1 = 0 := rfl
  have hx2 : X H2 = -2 := rfl
  have hy2 : Y H2 = -2 := rfl
  have hz2 : Z H2 = 0 := rfl
  simp only [PiLp.zero_apply,sub_zero,hZ,hx1,hy1,hz1] at h1
  have hzz : Z (e H1) = 0 := hZ _
  rcases h with h | h
  · rw [h,dist_sq_coordinates,dist_sq_coordinates] at h12
    simp only [hx1,hy1,hz1,hx2,hy2,hz2,hzz] at h12
    have hy : Y (e H1) = -X (e H1) := by nlinarith only [h1,h12]
    have hs : (X (e H1)-2)*(X (e H1)+2)=0 := by
      rw [hy] at h1
      nlinarith only [h1]
    refine Or.inl ⟨h,?_⟩
    rcases mul_eq_zero.mp hs with hx | hx
    · exact Or.inl (xyz_ext (by rw [hx1]; linarith only [hx])
        (by rw [hy1]; linarith only [hx,hy]) hzz)
    · refine Or.inr (xyz_ext ?_ ?_ ?_)
      · change X (e H1) = -X H1
        rw [hx1]; linarith only [hx]
      · change Y (e H1) = -Y H1
        rw [hy1]; linarith only [hx,hy]
      · change Z (e H1) = -Z H1
        simp only [hz1,hzz,neg_zero]
  · rw [h,dist_sq_coordinates,dist_sq_coordinates] at h12
    simp only [hx1,hy1,hz1,hx2,hy2,hz2,hzz] at h12
    have hy : Y (e H1) = X (e H1) := by nlinarith only [h1,h12]
    have hs : (X (e H1)-2)*(X (e H1)+2)=0 := by
      rw [hy] at h1
      nlinarith only [h1]
    refine Or.inr ⟨h,?_⟩
    rcases mul_eq_zero.mp hs with hx | hx
    · refine Or.inr (xyz_ext ?_ ?_ ?_)
      · change X (e H1) = -X H2
        rw [hx2]; linarith only [hx]
      · change Y (e H1) = -Y H2
        rw [hy2]; linarith only [hx,hy]
      · change Z (e H1) = -Z H2
        simp only [hz2,hzz,neg_zero]
    · exact Or.inl (xyz_ext (by rw [hx2]; linarith only [hx])
        (by rw [hy2]; linarith only [hx,hy]) hzz)

private lemma corner_in_pyramid : corner ∈ pyramid := by norm_num [corner,pyramid]
private lemma right_in_pyramid : lowRight ∈ pyramid := by norm_num [lowRight,pyramid]
private lemma north_in_pyramid : north ∈ pyramid := by norm_num [north,pyramid]
private lemma corner_dist : dist corner 0 ^ 2 = 108 := by
  rw [dist_sq_coordinates]
  norm_num [corner,PiLp.zero_apply]
private lemma right_dist : dist lowRight 0 ^ 2 = 108 := by
  rw [dist_sq_coordinates]
  norm_num [lowRight,PiLp.zero_apply]

private lemma impossible_from_corner (hP : IsCompact pyramid) {f : Space →ₗ[ℝ] ℝ}
    (e : Space ≃ᵢ Space) (he : e '' half f 0 = half (-f) 0)
    {a : Space} (ha : ∀ i, cutRows f i a < cutBounds 0 i)
    (hcorner : corner ∈ half f 0) : False := by
  have hz := apex_fixed hP e he ha
  obtain ⟨L,hL'⟩ := iso_affine e
  have hL (p : Space) : e p = L p := by simpa [hz] using hL' p
  have hZ := preserves_height e he L hL ha
  have haxis : e axisPt = axisPt := zaxis_fixed e hz hZ 5
  have hmid : e baseMid = baseMid := zaxis_fixed e hz hZ 10
  have hIP : axisPt ∈ interior pyramid := by
    rw [pyramid_region]
    exact strict_mem strict_pyramid
  have hhalf_to (p : Space) (hp : p ∈ half f 0) : e p ∈ half (-f) 0 := he ▸ ⟨p,hp,rfl⟩
  have hfaxis : f axisPt = 0 := by
    rcases le_total (f axisPt) 0 with hf | hf
    · have h := hhalf_to axisPt (half_eq f 0 ▸ ⟨interior_subset hIP,hf⟩)
      rw [haxis,half_eq] at h
      have hh := h.2
      change (-f) axisPt ≤ 0 at hh
      simp only [LinearMap.neg_apply] at hh
      linarith
    · have h : axisPt ∈ half (-f) 0 := by
        rw [half_eq]
        exact ⟨interior_subset hIP,by change (-f) axisPt ≤ 0; simp; linarith⟩
      obtain ⟨p,hp,hep⟩ := (he.symm ▸ h : axisPt ∈ e '' half f 0)
      have hp' := e.injective (hep.trans haxis.symm)
      rw [hp',half_eq] at hp
      exact le_antisymm hp.2 hf
  have hfmid : f baseMid = 0 := by
    have hh : baseMid = (2 : ℝ) • axisPt := by
      apply xyz_ext <;> norm_num [baseMid,axisPt,PiLp.smul_apply]
    rw [hh,map_smul,hfaxis,smul_zero]
  have hflip (p : Space) (hp : f p ≤ 0) : 0 ≤ f (e p) := by
    obtain ⟨r,hr,hstep⟩ := small_step isOpen_interior hIP p
    have ht : 0 < r/2 := by linarith
    have hs := interior_subset (hstep (r/2) (by rw [abs_of_pos ht]; linarith))
    have hj : axisPt+(r/2) • p ∈ half f 0 := by
      rw [half_eq]
      refine ⟨hs,?_⟩
      change f (axisPt+(r/2) • p) ≤ 0
      simp only [map_add,map_smul,hfaxis,zero_add,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le hp
    have hk := hhalf_to _ hj
    rw [half_eq] at hk
    have hh := hk.2
    change (-f) (e (axisPt+(r/2) • p)) ≤ 0 at hh
    rw [hL,map_add,map_smul,← hL axisPt,← hL p,haxis] at hh
    simp only [LinearMap.neg_apply,map_add,map_smul,hfaxis,zero_add,smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right (by linarith only [hh]) ht
  have hflip' (p : Space) (hp : 0 ≤ f p) : f (e p) ≤ 0 := by
    have hh := hflip (-p) (by simpa using hp)
    rw [hL,map_neg,← hL p,map_neg] at hh
    linarith
  have hcontact (p : Space) (hp : e p ∈ pyramid) (hpt : Z p = 10)
      (hd : dist p 0^2 = 108) : e p = lowRight ∨ e p = corner := by
    apply base_contact hp ((hZ p).trans hpt)
    rw [← hz,e.isometry.dist_eq,hd]
  have hcimage := hcontact corner (half_subset _ _ (hhalf_to _ hcorner)) (by rfl) corner_dist
  have hc2 : e H2 = H2 ∨ e H2 = H1 := by
    have hc : corner = H2+baseMid := by
      apply xyz_ext <;> norm_num [corner,H2,baseMid,PiLp.add_apply]
    have hr : lowRight = H1+baseMid := by
      apply xyz_ext <;> norm_num [lowRight,H1,baseMid,PiLp.add_apply]
    have hh : e corner = e H2 + baseMid := by rw [hc,hL,map_add,← hL H2,← hL baseMid,hmid]
    rcases hcimage with h | h
    · exact Or.inr (add_right_cancel (hh.symm.trans (h.trans hr)))
    · exact Or.inl (add_right_cancel (hh.symm.trans (h.trans hc)))
  have ha0 := ha (0 : Fin 7)
  change f a < 0 at ha0
  have lui (h1 : e (e H1) = H1) (h2 : e (e H2) = H2) (p : Space) : e (e p) = p := by
    have hL1 : L (L H1) = H1 := by simpa only [hL] using h1
    have hL2 : L (L H2) = H2 := by simpa only [hL] using h2
    have hL3 : L (L baseMid) = baseMid := by
      have hm : L baseMid = baseMid := (hL _).symm.trans hmid
      rw [hm,hm]
    conv_lhs => rw [hL,hL p,horizontal_basis p]
    simp only [map_add,map_smul,hL1,hL2,hL3]
    exact (horizontal_basis p).symm
  have hinv : ∀ p, e (e p) = p := by
    rcases horizontal_image_pair e hz hZ hc2 with ⟨h2,h1 | h1⟩ | ⟨h2,h1 | h1⟩
    · exact lui (by rw [h1,h1]) (by rw [h2,h2])
    · exact lui (by rw [h1,hL,map_neg,← hL H1,h1,neg_neg]) (by rw [h2,h2])
    · exact lui (by rw [h1,h2]) (by rw [h2,h1])
    · exfalso
      have hL1 : L (L H1) = -H1 := by
        have h : e (e H1) = -H1 := by rw [h1,hL,map_neg,← hL H2,h2]
        simpa only [hL] using h
      have hL2 : L (L H2) = -H2 := by
        have h : e (e H2) = -H2 := by rw [h2,h1]
        simpa only [hL] using h
      have hL3 : L (L baseMid) = baseMid := by
        have hm : L baseMid = baseMid := (hL _).symm.trans hmid
        rw [hm,hm]
      have hfa : f (e (e a)) = -f a := by
        conv_lhs => rw [hL,hL a,horizontal_basis a]
        simp only [map_add,map_smul,hL1,hL2,hL3,map_neg,hfmid,smul_zero,add_zero,smul_eq_mul]
        have h := congrArg f (horizontal_basis a)
        simp only [map_add,map_smul,hfmid,smul_zero,add_zero,smul_eq_mul] at h
        linarith only [h]
      have h := hflip' _ (hflip a ha0.le)
      linarith only [hfa,h,ha0]
  have hrev : e '' half (-f) 0 = half f 0 := by
    rw [← he,← Set.image_comp]
    have hi : (e : Space → Space) ∘ e = id := funext hinv
    rw [hi,Set.image_id]
  have hU : pyramid = half f 0 ∪ half (-f) 0 := by
    ext p
    rw [half_eq,half_eq]
    change p ∈ pyramid ↔ (p ∈ pyramid ∧ f p ≤ 0) ∨ (p ∈ pyramid ∧ (-f) p ≤ 0)
    simp only [LinearMap.neg_apply,neg_nonpos]
    constructor
    · intro hp
      exact (le_total (f p) 0).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
    · tauto
  have hsym : e '' pyramid = pyramid := by
    rw [hU,Set.image_union,he,hrev,union_comm]
  have hmap (p : Space) (hp : p ∈ pyramid) : e p ∈ pyramid := hsym ▸ ⟨p,hp,rfl⟩
  have hrimage := hcontact lowRight (hmap _ right_in_pyramid) (by rfl) right_dist
  have hdistinct : corner ≠ lowRight := by
    intro hh
    have hh' := congrArg (coord 0) hh
    norm_num [corner,lowRight] at hh'
  have hec : e corner = corner ∧ e lowRight = lowRight ∨
      e corner = lowRight ∧ e lowRight = corner := by
    rcases hcimage with h1 | h1 <;> rcases hrimage with h2 | h2
    · exact False.elim (hdistinct (e.injective (h1.trans h2.symm)))
    · exact Or.inr ⟨h1,h2⟩
    · exact Or.inl ⟨h1,h2⟩
    · exact False.elim (hdistinct (e.injective (h1.trans h2.symm)))
  have cexpr : corner = H2+baseMid := by
    apply xyz_ext <;> norm_num [corner,H2,baseMid,PiLp.add_apply]
  have rexpr : lowRight = H1+baseMid := by
    apply xyz_ext <;> norm_num [lowRight,H1,baseMid,PiLp.add_apply]
  have hm : L baseMid = baseMid := (hL _).symm.trans hmid
  rcases hec with ⟨hc,hr⟩ | ⟨hc,hr⟩
  · have h1 : L H1 = H1 := add_right_cancel (by simpa only [hL,rexpr,map_add,hm] using hr)
    have h2 : L H2 = H2 := add_right_cancel (by simpa only [hL,cexpr,map_add,hm] using hc)
    have ha' : e a = a := by
      conv_lhs => rw [hL,horizontal_basis a]
      simp only [map_add,map_smul,h1,h2,hm]
      exact (horizontal_basis a).symm
    exact (not_le_of_gt ha0) (ha' ▸ hflip a ha0.le)
  · have h1 : L H1 = H2 := add_right_cancel (by simpa only [hL,rexpr,map_add,hm,cexpr] using hr)
    have h2 : L H2 = H1 := add_right_cancel (by simpa only [hL,cexpr,map_add,hm,rexpr] using hc)
    have hn : e north = pt (-1) 2 10 := by
      rw [hL,horizontal_basis north,map_add,map_add,map_smul,map_smul,map_smul,h1,h2,hm]
      apply xyz_ext <;> norm_num [north,baseMid,H1,H2,PiLp.add_apply,PiLp.smul_apply]
    have hp := hmap _ north_in_pyramid
    rw [hn] at hp
    norm_num [pyramid] at hp

private lemma pyramid_no_convex_cut :
    ¬ (∃ A B : Set Space, Convex ℝ A ∧ Convex ℝ B ∧ (interior A).Nonempty ∧
        (interior B).Nonempty ∧ IsCut pyramid A B ∧ Congruent A B) := by
  rintro ⟨A,B,hAc,hBc,hAi,hBi,hcut,e,he⟩
  have hcompact : IsCompact pyramid := by
    obtain ⟨S,hS,_⟩ := pyramid_example.1
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f,c,hA,hB,⟨a,ha,haf⟩,⟨b,hb,hbf⟩⟩ :=
    convex_cut_closures convex_pyramid hcompact.isClosed hAc hBc hAi hBi hcut
  have he' : e '' closure A = closure B :=
    (e.toHomeomorph.image_closure A).trans (congrArg closure he)
  rw [hA,hB,← half_eq] at he'
  have hregion : pyramid ∩ {p | c ≤ f p} = half (-f) (-c) := by rw [half_eq]; simp
  rw [hregion] at he'
  have hpa : a ∈ interior pyramid := interior_mono (hcut.1.symm ▸ subset_union_left) ha
  have hpb : b ∈ interior pyramid := interior_mono (hcut.1.symm ▸ subset_union_right) hb
  have hsa : ∀ j, cutRows f j a < cutBounds c j := by
    intro j
    exact Fin.cases haf (pyramid_interior_rows hpa) j
  have hsb : ∀ j, cutRows (-f) j b < cutBounds (-c) j := by
    intro j
    exact Fin.cases (by change (-f) b < -c; simp; exact hbf) (pyramid_interior_rows hpb) j
  have hc := apex_forced e he' hsa hsb
  subst c
  simp only [neg_zero] at he' hsb
  rcases le_total (f corner) 0 with h | h
  · exact impossible_from_corner hcompact e he' hsa (half_eq f 0 ▸ ⟨corner_in_pyramid,h⟩)
  · have hi : e.symm '' half (-f) 0 = half (-(-f)) 0 := by
      have h := congrArg (fun S : Set Space => e.symm '' S) he'
      change e.symm '' (e '' half f 0) = _ at h
      rw [undo_image] at h
      simpa only [neg_neg] using h.symm
    exact impossible_from_corner hcompact e.symm hi hsb
      (half_eq (-f) 0 ▸ ⟨corner_in_pyramid,by change (-f) corner ≤ 0; simpa⟩)

theorem OMA.solution : type_of% @OMA.S_mo_472185.main := by
  obtain ⟨hP,hA,hB,hCut,hCong⟩ := pyramid_example
  exact ⟨pyramid,hP,⟨pieceA,pieceB,hA,hB,hCut,hCong⟩,pyramid_no_convex_cut⟩
