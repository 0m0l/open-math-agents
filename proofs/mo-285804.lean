import OMAStatements.S_mo_285804

/- Crux. For every topological space T, every pair U, V of open subsets
with U ∪ V = T, every singular rational 1-cycle z supported in U ∩ V
whose class in H₁(U ∩ V; ℚ) is nonzero, and all singular rational
2-chains A and B supported in U and V respectively with ∂A = z = ∂B,
every singular rational 3-chain D on T satisfies ∂D ≠ A − B.
The subdivision must tame an arbitrary filling D while preserving the
nonzero evaluation of the subdivided edge cycle in the intersection. -/

namespace OMA.MO285804

open scoped BigOperators commutatorElement

private structure Area (ι : Type*) where
  displacement : ι ⊕ ι → ℝ
  matrix : Matrix ι ι ℝ

private theorem Area.ext' {ι : Type*} {a b : Area ι}
    (h₁ : a.displacement = b.displacement) (h₂ : a.matrix = b.matrix) : a = b := by
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

private def twist {ι : Type*} (a b : ι ⊕ ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.vecMulVec (a ∘ Sum.inl) (b ∘ Sum.inr)

private theorem twist_apply {ι : Type*} (a b : ι ⊕ ι → ℝ) (i j : ι) :
    twist a b i j = a (.inl i) * b (.inr j) := rfl

private def areaMul {ι : Type*} (a b : Area ι) : Area ι :=
  ⟨a.displacement + b.displacement, a.matrix + b.matrix +
    twist a.displacement b.displacement⟩

private def areaInv {ι : Type*} (a : Area ι) : Area ι :=
  ⟨-a.displacement, -a.matrix + twist a.displacement a.displacement⟩

private def areaOne {ι : Type*} : Area ι := ⟨0, 0⟩

private instance {ι : Type*} : Group (Area ι) where
  one := areaOne
  mul := areaMul
  inv := areaInv
  mul_assoc a b c := by
    change areaMul (areaMul a b) c = areaMul a (areaMul b c)
    apply Area.ext'
    · exact add_assoc _ _ _
    · ext i j
      simp only [areaMul, Matrix.add_apply, twist_apply, Pi.add_apply]
      ring
  one_mul a := by
    change areaMul areaOne a = a
    apply Area.ext'
    · exact zero_add _
    · ext i j
      simp [areaMul, areaOne, twist_apply]
  mul_one a := by
    change areaMul a areaOne = a
    apply Area.ext'
    · exact add_zero _
    · ext i j
      simp [areaMul, areaOne, twist_apply]
  inv_mul_cancel a := by
    change areaMul (areaInv a) a = areaOne
    apply Area.ext'
    · exact neg_add_cancel _
    · ext i j
      simp only [areaMul, areaInv, areaOne, Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, twist_apply, Pi.neg_apply]
      ring

@[simp] private theorem disp_one {ι : Type*} : (1 : Area ι).displacement = 0 := rfl
@[simp] private theorem matrix_one {ι : Type*} : (1 : Area ι).matrix = 0 := rfl

@[simp] private theorem disp_mul {ι : Type*} (a b : Area ι) :
    (a * b).displacement = a.displacement + b.displacement := rfl

@[simp] private theorem matrix_mul {ι : Type*} (a b : Area ι) :
    (a * b).matrix = a.matrix + b.matrix + twist a.displacement b.displacement := rfl

@[simp] private theorem disp_inv {ι : Type*} (a : Area ι) :
    a⁻¹.displacement = -a.displacement := rfl

@[simp] private theorem matrix_inv {ι : Type*} (a : Area ι) :
    a⁻¹.matrix = -a.matrix + twist a.displacement a.displacement := rfl

@[simp] private theorem twist_zero_left {ι : Type*} (a : ι ⊕ ι → ℝ) : twist 0 a = 0 := by
  ext i j
  simp [twist_apply]

@[simp] private theorem twist_zero_right {ι : Type*} (a : ι ⊕ ι → ℝ) : twist a 0 = 0 := by
  ext i j
  simp [twist_apply]

@[simp] private theorem disp_comm {ι : Type*} (a b : Area ι) :
    (⁅a, b⁆).displacement = 0 := by
  simp [commutatorElement_def, add_assoc, add_left_comm, add_comm]

private theorem matrix_comm {ι : Type*} (a b : Area ι) :
    (⁅a, b⁆).matrix = twist a.displacement b.displacement - twist b.displacement a.displacement := by
  ext i j
  simp only [commutatorElement_def, matrix_mul, disp_mul, matrix_inv, disp_inv, Matrix.add_apply,
    Matrix.sub_apply, Matrix.neg_apply, twist_apply, Pi.add_apply, Pi.neg_apply]
  ring

private theorem rank_add {ι : Type*} [Fintype ι] (a b : Matrix ι ι ℝ) :
    (a + b).rank ≤ a.rank + b.rank := by
  classical
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_sup.mpr ⟨a.mulVecLin v, ⟨v, rfl⟩, b.mulVecLin v, ⟨v, rfl⟩, rfl⟩

private theorem rank_comm {ι : Type*} [Fintype ι] (a b : Area ι) :
    (⁅a, b⁆).matrix.rank ≤ 2 := by
  rw [matrix_comm, sub_eq_add_neg]
  refine (rank_add _ _).trans ?_
  have ha := Matrix.rank_vecMulVec_le (a.displacement ∘ Sum.inl) (b.displacement ∘ Sum.inr)
  have hb := Matrix.rank_vecMulVec_le (fun i ↦ -b.displacement (.inl i)) (a.displacement ∘ Sum.inr)
  have hneg : -twist b.displacement a.displacement =
      Matrix.vecMulVec (fun i ↦ -b.displacement (.inl i)) (a.displacement ∘ Sum.inr) := by
    ext i j
    simp [twist_apply, Matrix.vecMulVec]
  rw [hneg]
  exact Nat.add_le_add ha hb

private theorem matrix_pow {ι : Type*} (a : Area ι) (h : a.displacement = 0) (r : ℕ) :
    (a ^ r).matrix = r • a.matrix := by
  induction r with
  | zero => simp
  | succ r ih => simp [pow_succ, h, ih, succ_nsmul]

private theorem rank_bound {A : Type*} [Group A] {ι : Type*} [Fintype ι]
    (f : A →* Area ι) (l : List (A × A)) :
    (f (l.map (fun ab ↦ ⁅ab.1, ab.2⁆)).prod).matrix.rank ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons ab l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_commutatorElement, matrix_mul,
      disp_comm, twist_zero_left, add_zero, List.length_cons]
    exact (rank_add _ _).trans (by
      calc
        _ ≤ 2 + 2 * l.length := Nat.add_le_add (rank_comm _ _) ih
        _ = _ := by omega)

private theorem exists_commutator_list {A : Type*} [Group A] {a : A} (ha : a ∈ commutator A) :
    ∃ l : List (A × A), (l.map (fun ab ↦ ⁅ab.1, ab.2⁆)).prod = a := by
  rw [commutator_eq_closure] at ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b, c, rfl⟩ := mem_commutatorSet_iff.mp ha
    exact ⟨[(b, c)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul a b ha hb ia ib =>
    obtain ⟨l, rfl⟩ := ia
    obtain ⟨m, rfl⟩ := ib
    exact ⟨l ++ m, by simp⟩
  | inv a ha ia =>
    obtain ⟨l, rfl⟩ := ia
    refine ⟨l.reverse.map Prod.swap, ?_⟩
    simp only [List.map_map, List.map_reverse]
    rw [List.prod_reverse_noncomm, ← List.map_map]
    congr 2
    simp only [List.map_map]
    apply List.map_congr_left
    intro ab _
    exact commutatorElement_inv ab.2 ab.1

private theorem not_power_mem_commutator {A : Type*} [Group A] (a : A)
    (f : ∀ n : ℕ, A →* Area (Fin n))
    (hd : ∀ n, (f n a).displacement = 0)
    (c : ℝ) (hc₀ : c ≠ 0)
    (hm : ∀ n, (f n a).matrix = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∀ r : ℕ, r ≠ 0 → a ^ r ∉ commutator A := by
  intro r hr hc
  obtain ⟨l, hl⟩ := exists_commutator_list hc
  let n := 2 * l.length + 1
  have h := rank_bound (f n) l
  have hrc : (r : ℝ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast hr) hc₀
  rw [hl, map_pow, matrix_pow _ (hd n), hm n, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hrc),
    Matrix.rank_one, Fintype.card_fin] at h
  omega

open scoped unitInterval
open Set Topology

private abbrev Circle := AddCircle (1 : ℝ)

private def circleQuotient : C(ℝ, Circle) :=
  ⟨(↑), AddCircle.continuous_mk' 1⟩

private theorem circle_covering : IsCoveringMap circleQuotient :=
  AddCircle.isCoveringMap_coe 1

private theorem circleQuotient_eq_zero (x : ℝ) :
    circleQuotient x = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  change (x : Circle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

private theorem circleQuotient_add_int (x : ℝ) (k : ℤ) :
    circleQuotient (x + k) = circleQuotient x := by
  change ((x + k : ℝ) : Circle) = (x : Circle)
  rw [AddCircle.coe_add, show ((k : ℝ) : Circle) = 0 from
    (circleQuotient_eq_zero _).mpr ⟨k, rfl⟩, add_zero]

private abbrev Earring (ι : Type*) :=
  {x : ι → Circle // ∀ i j, i ≠ j → x i = 0 ∨ x j = 0}

private def origin {ι : Type*} : Earring ι :=
  ⟨0, fun _ _ _ ↦ Or.inl rfl⟩

private def reflect {ι : Type*} : C(Earring ι, Earring ι) where
  toFun x := ⟨-x.val, fun i j h ↦ (x.property i j h).imp
    (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _

private instance {ι : Type*} : MulAction ℤˣ (Earring ι) where
  smul g x := ⟨(g : ℤ) • x.val, fun i j h ↦ (x.property i j h).imp
    (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  one_smul x := Subtype.ext (one_zsmul _)
  mul_smul g h x := Subtype.ext (mul_zsmul _ _ _)

private theorem smul_reflect {ι : Type*} (x : Earring ι) :
    (-1 : ℤˣ) • x = reflect x := by
  apply Subtype.ext
  exact neg_one_zsmul _

private instance {ι : Type*} : ContinuousConstSMul ℤˣ (Earring ι) where
  continuous_const_smul g := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa only [one_smul] using continuous_id'
    · simpa only [smul_reflect] using (reflect (ι := ι)).continuous

private theorem proper_of_finite {G X : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] : ProperSMul G X := by
  let f : G × X → G × (X × X) := fun gx ↦ (gx.1, (gx.1 • gx.2, gx.2))
  have hs : Continuous (fun gx : G × X ↦ gx.1 • gx.2) :=
    continuous_prod_of_discrete_left.mpr continuous_const_smul
  have hf : Continuous f := continuous_fst.prodMk (hs.prodMk continuous_snd)
  have he : IsEmbedding f := .of_leftInverse (fun _ ↦ rfl)
    (continuous_fst.prodMk continuous_snd.snd) hf
  have hr : Set.range f = {p | p.2.1 = p.1 • p.2.2} := by
    ext ⟨g, a, b⟩
    constructor
    · rintro ⟨⟨g', x⟩, h⟩
      change (g', g' • x, x) = (g, a, b) at h
      simpa only [← h] using (show f (g', x) ∈ {p | p.2.1 = p.1 • p.2.2} from rfl)
    · intro h
      change a = g • b at h
      exact ⟨(g, b), by rw [h]⟩
  have hc : IsClosed (Set.range f) := by
    rw [hr]
    exact isClosed_eq continuous_snd.fst
      (hs.comp (continuous_fst.prodMk continuous_snd.snd))
  exact ⟨isProperMap_snd_of_compactSpace.comp (IsClosedEmbedding.mk he hc).isProperMap⟩

private abbrev LatticeAxes :=
  {p : ℝ × ℝ // circleQuotient p.1 = 0 ∨ circleQuotient p.2 = 0}

private noncomputable def phase (p : LatticeAxes) : Circle := by
  classical
  exact if circleQuotient p.val.1 = 0 then circleQuotient (p.val.1 * p.val.2) else 0

private theorem phase_horizontal (p : LatticeAxes) (h : circleQuotient p.val.2 = 0) :
    phase p = 0 := by
  classical
  unfold phase
  split_ifs with hx
  · obtain ⟨a, ha⟩ := (circleQuotient_eq_zero _).mp hx
    obtain ⟨b, hb⟩ := (circleQuotient_eq_zero _).mp h
    exact (circleQuotient_eq_zero _).mpr ⟨a * b, by rw [Int.cast_mul, ha, hb]⟩
  · rfl

private theorem phase_continuous : Continuous phase := by
  classical
  let D : Set LatticeAxes := {p | circleQuotient p.val.1 = 0}
  have hD : IsClosed D := isClosed_eq
    (circleQuotient.continuous.comp continuous_subtype_val.fst) continuous_const
  have hsub : closure Dᶜ ⊆ {p | circleQuotient p.val.2 = 0} := by
    refine closure_minimal ?_
      (isClosed_eq (circleQuotient.continuous.comp continuous_subtype_val.snd) continuous_const)
    intro p hp
    exact p.property.resolve_left hp
  have hp : Continuous (fun p : LatticeAxes ↦ circleQuotient (p.val.1 * p.val.2)) :=
    circleQuotient.continuous.comp (continuous_subtype_val.fst.mul continuous_subtype_val.snd)
  change Continuous (D.piecewise (fun p ↦ circleQuotient (p.val.1 * p.val.2)) (fun _ ↦ 0))
  refine hp.piecewise (fun p h ↦ ?_) continuous_const
  have h₁ : p ∈ D := hD.frontier_subset h
  have h₂ : p ∈ closure Dᶜ :=
    frontier_subset_closure (by simpa only [frontier_compl] using h)
  simpa [phase, show circleQuotient p.val.1 = 0 from h₁] using phase_horizontal p (hsub h₂)

private noncomputable def liftCircle (p : Path (0 : Circle) 0) : C(I, ℝ) :=
  circle_covering.liftPath p 0 (p.source.trans rfl)

private theorem liftCircle_zero (p : Path (0 : Circle) 0) : liftCircle p 0 = 0 :=
  circle_covering.liftPath_zero ..

private theorem liftCircle_apply (p : Path (0 : Circle) 0) (t : I) :
    circleQuotient (liftCircle p t) = p t :=
  congr_fun (circle_covering.liftPath_lifts ..) t

private theorem liftCircle_one_int (p : Path (0 : Circle) 0) :
    ∃ k : ℤ, (k : ℝ) = liftCircle p 1 :=
  (circleQuotient_eq_zero _).mp ((liftCircle_apply p 1).trans p.target)

private def coordinate {ι : Type*} (i : ι) : C(Earring ι, Circle) :=
  ⟨fun p ↦ p.val i, (continuous_apply i).comp continuous_subtype_val⟩

private def coordPath {ι : Type*} (i : ι) (p : Path (origin : Earring ι) origin) :
    Path (0 : Circle) 0 where
  toContinuousMap := (coordinate i).comp p.toContinuousMap
  source' := congrArg (coordinate i) p.source
  target' := congrArg (coordinate i) p.target

private noncomputable def latticePath {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p : Path (origin : Earring ι) origin) : C(I, LatticeAxes) where
  toFun t := ⟨(liftCircle (coordPath i p) t,
    liftCircle (coordPath j p) t), by
      change circleQuotient (liftCircle (coordPath i p) t) = 0 ∨
        circleQuotient (liftCircle (coordPath j p) t) = 0
      rw [liftCircle_apply, liftCircle_apply]
      exact (p t).property i j hij⟩
  continuous_toFun := (Continuous.prodMk (ContinuousMap.continuous _)
    (ContinuousMap.continuous _)).subtype_mk _

private noncomputable def phasePath {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p : Path (origin : Earring ι) origin) : Path (0 : Circle) 0 where
  toContinuousMap := (⟨phase, phase_continuous⟩ : C(LatticeAxes, Circle)).comp (latticePath i j hij p)
  source' := phase_horizontal _ (by
    change circleQuotient (liftCircle (coordPath j p) 0) = 0
    rw [liftCircle_zero]
    rfl)
  target' := phase_horizontal _ (by
    change circleQuotient (liftCircle (coordPath j p) 1) = 0
    rw [liftCircle_apply]
    exact (coordPath j p).target)


private theorem circleQuotient_add (x y : ℝ) :
    circleQuotient (x + y) = circleQuotient x + circleQuotient y :=
  AddCircle.coe_add 1 x y

private theorem circleQuotient_neg (x : ℝ) :
    circleQuotient (-x) = -circleQuotient x :=
  AddCircle.coe_neg _

private def shiftAxes (p : LatticeAxes) (a b : ℤ) : LatticeAxes :=
  ⟨(p.val.1 + a, p.val.2 + b), by
    change circleQuotient (p.val.1 + a) = 0 ∨ circleQuotient (p.val.2 + b) = 0
    rw [circleQuotient_add_int, circleQuotient_add_int]
    exact p.property⟩

private theorem phase_shift (p : LatticeAxes) (a b : ℤ) :
    phase (shiftAxes p a b) = phase p + circleQuotient ((a : ℝ) * p.val.2) := by
  classical
  simp only [phase, shiftAxes, circleQuotient_add_int]
  split_ifs with h
  · obtain ⟨k, hk⟩ := (circleQuotient_eq_zero _).mp h
    have he : (p.val.1 + a) * (p.val.2 + b) =
        p.val.1 * p.val.2 + a * p.val.2 + ((k + a) * b : ℤ) := by
      push_cast
      rw [hk]
      ring
    rw [he, circleQuotient_add_int, circleQuotient_add]
  · obtain ⟨k, hk⟩ := (circleQuotient_eq_zero _).mp (p.property.resolve_left h)
    rw [← hk, zero_add]
    exact ((circleQuotient_eq_zero _).mpr ⟨a * k, Int.cast_mul _ _⟩).symm

private theorem liftCircle_homotopic {p q : Path (0 : Circle) 0} (h : p.Homotopic q) :
    liftCircle p 1 = liftCircle q 1 :=
  circle_covering.liftPath_apply_one_eq_of_homotopicRel h 0 _ _

private noncomputable def liftCoordHomotopy {ι : Type*} (i : ι)
    {p q : Path (origin : Earring ι) origin} (H : p.Homotopy q) :
    (liftCircle (coordPath i p)).HomotopyRel (liftCircle (coordPath i q)) {0, 1} :=
  circle_covering.liftHomotopyRel (H.compContinuousMap (coordinate i))
    ⟨0, Or.inl rfl, by rw [liftCircle_zero, liftCircle_zero]⟩
    (funext (liftCircle_apply _)) (funext (liftCircle_apply _))

private theorem liftCoordHomotopy_apply {ι : Type*} (i : ι)
    {p q : Path (origin : Earring ι) origin} (H : p.Homotopy q) (t : I × I) :
    circleQuotient (liftCoordHomotopy i H t) = coordinate i (H t) := by
  exact congr_fun (circle_covering.liftHomotopy_lifts
    (H.compContinuousMap (coordinate i)) (liftCircle (coordPath i p))
    (fun a ↦ ((H.compContinuousMap (coordinate i)).apply_zero a).trans
      ((liftCircle_apply (coordPath i p) a).symm))) t

private noncomputable def latticeHomotopy {ι : Type*} (i j : ι) (hij : i ≠ j)
    {p q : Path (origin : Earring ι) origin} (H : p.Homotopy q) :
    (latticePath i j hij p).HomotopyRel (latticePath i j hij q) {0, 1} where
  toFun t := ⟨(liftCoordHomotopy i H t, liftCoordHomotopy j H t), by
    change circleQuotient (liftCoordHomotopy i H t) = 0 ∨
      circleQuotient (liftCoordHomotopy j H t) = 0
    rw [liftCoordHomotopy_apply, liftCoordHomotopy_apply]
    exact (H t).property i j hij⟩
  continuous_toFun := ((liftCoordHomotopy i H).continuous.prodMk
    (liftCoordHomotopy j H).continuous).subtype_mk _
  map_zero_left t := Subtype.ext (Prod.ext
    ((liftCoordHomotopy i H).apply_zero t) ((liftCoordHomotopy j H).apply_zero t))
  map_one_left t := Subtype.ext (Prod.ext
    ((liftCoordHomotopy i H).apply_one t) ((liftCoordHomotopy j H).apply_one t))
  prop' s t ht := Subtype.ext (Prod.ext
    ((liftCoordHomotopy i H).eq_fst s ht) ((liftCoordHomotopy j H).eq_fst s ht))

private theorem phasePath_homotopic {ι : Type*} (i j : ι) (hij : i ≠ j)
    {p q : Path (origin : Earring ι) origin} (h : p.Homotopic q) :
    (phasePath i j hij p).Homotopic (phasePath i j hij q) := by
  obtain ⟨H⟩ := h
  exact ⟨(latticeHomotopy i j hij H).compContinuousMap ⟨phase, phase_continuous⟩⟩

private noncomputable def joinReal (a b : C(I, ℝ)) (hb : b 0 = 0) : C(I, ℝ) :=
  (⟨a, rfl, rfl⟩ : Path (a 0) (a 1)).trans
    (⟨⟨fun t ↦ a 1 + b t, continuous_const.add b.continuous⟩,
      by change a 1 + b 0 = a 1; rw [hb, add_zero], rfl⟩ : Path (a 1) (a 1 + b 1))

private theorem joinReal_zero (a b : C(I, ℝ)) (hb : b 0 = 0) :
    joinReal a b hb 0 = a 0 :=
  Path.source _

private theorem joinReal_one (a b : C(I, ℝ)) (hb : b 0 = 0) :
    joinReal a b hb 1 = a 1 + b 1 :=
  Path.target _

private theorem joinReal_apply (a b : C(I, ℝ)) (hb : b 0 = 0) (t : I) :
    joinReal a b hb t =
      if h : (t : ℝ) ≤ 1 / 2 then a ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
      else a 1 + b ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ :=
  Path.trans_apply _ _ t

private theorem liftCircle_trans (p q : Path (0 : Circle) 0) :
    liftCircle (p.trans q) = joinReal (liftCircle p) (liftCircle q) (liftCircle_zero q) := by
  symm
  apply (circle_covering.eq_liftPath_iff' _).mpr
  refine ⟨funext fun t ↦ ?_, (joinReal_zero ..).trans (liftCircle_zero _)⟩
  change circleQuotient (joinReal _ _ _ t) = (p.trans q) t
  rw [joinReal_apply, Path.trans_apply]
  split_ifs
  · exact liftCircle_apply _ _
  · obtain ⟨k, hk⟩ := liftCircle_one_int p
    rw [← hk, add_comm ((k : ℝ)), circleQuotient_add_int, liftCircle_apply]

private theorem coordPath_trans {ι : Type*} (i : ι)
    (p q : Path (origin : Earring ι) origin) :
    coordPath i (p.trans q) = (coordPath i p).trans (coordPath i q) := by
  change (p.trans q).map (coordinate i).continuous =
    (p.map (coordinate i).continuous).trans (q.map (coordinate i).continuous)
  exact Path.map_trans p q _

private noncomputable def phaseCorrection {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p q : Path (origin : Earring ι) origin) : C(I, ℝ) :=
  ⟨fun t ↦ liftCircle (phasePath i j hij q) t +
      liftCircle (coordPath i p) 1 * liftCircle (coordPath j q) t,
    (liftCircle (phasePath i j hij q)).continuous.add
      (continuous_const.mul (liftCircle (coordPath j q)).continuous)⟩

private theorem phaseCorrection_zero {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p q : Path (origin : Earring ι) origin) :
    phaseCorrection i j hij p q 0 = 0 := by
  change liftCircle (phasePath i j hij q) 0 +
      liftCircle (coordPath i p) 1 * liftCircle (coordPath j q) 0 = 0
  rw [liftCircle_zero, liftCircle_zero, mul_zero, add_zero]

private theorem liftPhase_trans {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p q : Path (origin : Earring ι) origin) :
    liftCircle (phasePath i j hij (p.trans q)) =
      joinReal (liftCircle (phasePath i j hij p)) (phaseCorrection i j hij p q)
        (phaseCorrection_zero i j hij p q) := by
  symm
  apply (circle_covering.eq_liftPath_iff' _).mpr
  refine ⟨funext fun t ↦ ?_, (joinReal_zero ..).trans (liftCircle_zero _)⟩
  obtain ⟨a, ha⟩ := liftCircle_one_int (coordPath i p)
  obtain ⟨b, hb⟩ := liftCircle_one_int (coordPath j p)
  obtain ⟨c, hc⟩ := liftCircle_one_int (phasePath i j hij p)
  change circleQuotient (joinReal _ _ _ t) = phase (latticePath i j hij (p.trans q) t)
  rw [joinReal_apply]
  split_ifs with ht
  · have hp : latticePath i j hij (p.trans q) t =
        latticePath i j hij p ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ := by
      apply Subtype.ext
      change (liftCircle (coordPath i (p.trans q)) t, liftCircle (coordPath j (p.trans q)) t) = _
      simp only [coordPath_trans, liftCircle_trans, joinReal_apply, dif_pos ht]
      rfl
    rw [liftCircle_apply, hp]
    rfl
  · let s : I := ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
    have hq : latticePath i j hij (p.trans q) t =
        shiftAxes (latticePath i j hij q s) a b := by
      apply Subtype.ext
      change (liftCircle (coordPath i (p.trans q)) t, liftCircle (coordPath j (p.trans q)) t) =
        (liftCircle (coordPath i q) s + a, liftCircle (coordPath j q) s + b)
      simp only [coordPath_trans, liftCircle_trans, joinReal_apply, dif_neg ht, ← ha, ← hb]
      exact Prod.ext (add_comm _ _) (add_comm _ _)
    change circleQuotient (liftCircle (phasePath i j hij p) 1 + phaseCorrection i j hij p q s) =
      phase (latticePath i j hij (p.trans q) t)
    rw [hq, phase_shift, ← hc, add_comm ((c : ℝ)), circleQuotient_add_int]
    change circleQuotient (liftCircle (phasePath i j hij q) s +
      liftCircle (coordPath i p) 1 * liftCircle (coordPath j q) s) =
      phasePath i j hij q s + circleQuotient ((a : ℝ) * liftCircle (coordPath j q) s)
    rw [circleQuotient_add, liftCircle_apply, ha]

private abbrev EarringLoops (κ : Type*) := FundamentalGroup (Earring (κ ⊕ κ)) origin

private noncomputable def pathArea {ι κ : Type*} (f : ι → κ)
    (p : Path (origin : Earring (κ ⊕ κ)) origin) : Area ι where
  displacement i := liftCircle (coordPath (i.map f f) p) 1
  matrix i j := liftCircle (phasePath (Sum.inl (β := κ) (f i)) (Sum.inr (f j))
    (fun h ↦ nomatch h) p) 1

private theorem pathArea_trans {ι κ : Type*} (f : ι → κ)
    (p q : Path (origin : Earring (κ ⊕ κ)) origin) :
    pathArea f (p.trans q) = pathArea f p * pathArea f q := by
  apply Area.ext'
  · funext i
    simp only [pathArea, disp_mul, Pi.add_apply, coordPath_trans, liftCircle_trans, joinReal_one]
  · ext i j
    simp only [pathArea, matrix_mul, Matrix.add_apply, twist_apply, liftPhase_trans, joinReal_one]
    exact (add_assoc _ _ _).symm

private theorem liftCircle_const (p : Path (0 : Circle) 0) (h : ∀ t, p t = 0) :
    liftCircle p = .const I 0 := by
  symm
  exact (circle_covering.eq_liftPath_iff' _).mpr ⟨funext fun t ↦ (h t).symm, rfl⟩

private theorem pathArea_refl {ι κ : Type*} (f : ι → κ) :
    pathArea f (Path.refl (origin : Earring (κ ⊕ κ))) = 1 := by
  have h := pathArea_trans f (Path.refl (origin : Earring (κ ⊕ κ))) (Path.refl origin)
  have he : (Path.refl (origin : Earring (κ ⊕ κ))).trans (Path.refl origin) = Path.refl origin := by
    ext t
    rw [Path.trans_apply]
    split_ifs <;> rfl
  rw [he] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

private theorem pathArea_homotopic {ι κ : Type*} (f : ι → κ)
    {p q : Path (origin : Earring (κ ⊕ κ)) origin} (h : p.Homotopic q) :
    pathArea f p = pathArea f q := by
  apply Area.ext'
  · funext i
    exact liftCircle_homotopic (h.map (coordinate (i.map f f)))
  · ext i j
    exact liftCircle_homotopic (phasePath_homotopic _ _ _ h)

private noncomputable def loopArea {ι κ : Type*} (f : ι → κ) :
    EarringLoops κ →* Area ι where
  toFun p := (Quotient.lift (pathArea f) (fun p q h ↦ pathArea_homotopic f h) p)⁻¹
  map_one' := by
    change (pathArea f (Path.refl origin))⁻¹ = 1
    rw [pathArea_refl, inv_one]
  map_mul' p q := by
    induction p using Quotient.inductionOn with
    | h p =>
      induction q using Quotient.inductionOn with
      | h q =>
        change (pathArea f (q.trans p))⁻¹ = (pathArea f p)⁻¹ * (pathArea f q)⁻¹
        rw [pathArea_trans, mul_inv_rev]

private theorem loopArea_mk {ι κ : Type*} (f : ι → κ)
    (p : Path (origin : Earring (κ ⊕ κ)) origin) :
    loopArea f (Path.Homotopic.Quotient.mk p) = (pathArea f p)⁻¹ := rfl

private noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clip_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private theorem clip_one {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  rw [clip, min_eq_left h, max_eq_right zero_le_one]

private noncomputable def segment (r x : ℝ) : ℝ := clip (x - r) - clip (x - r - 2)

private theorem segment_zero_left {r x : ℝ} (h : x ≤ r) : segment r x = 0 := by
  rw [segment, clip_zero (by linarith), clip_zero (by linarith), sub_zero]

private theorem segment_zero_right {r x : ℝ} (h : r + 3 ≤ x) : segment r x = 0 := by
  rw [segment, clip_one (by linarith), clip_one (by linarith), sub_self]

private theorem segment_one {r x : ℝ} (hl : r + 1 ≤ x) (hr : x ≤ r + 2) :
    segment r x = 1 := by
  rw [segment, clip_one (by linarith), clip_zero (by linarith), sub_zero]

private theorem circleQuotient_one : circleQuotient 1 = 0 :=
  (circleQuotient_eq_zero _).mpr ⟨1, by norm_num⟩

private theorem circleQuotient_segment_support {r x : ℝ}
    (h : circleQuotient (segment r x) ≠ 0) :
    (r < x ∧ x < r + 1) ∨ (r + 2 < x ∧ x < r + 3) := by
  have h₀ : r < x := lt_of_not_ge (fun hx ↦ h (by rw [segment_zero_left hx]; rfl))
  have h₃ : x < r + 3 := lt_of_not_ge (fun hx ↦ h (by rw [segment_zero_right hx]; rfl))
  rcases lt_or_ge x (r + 1) with h₁ | h₁
  · exact Or.inl ⟨h₀, h₁⟩
  · rcases lt_or_ge (r + 2) x with h₂ | h₂
    · exact Or.inr ⟨h₂, h₃⟩
    · exact False.elim (h ((congrArg circleQuotient (segment_one h₁ h₂)).trans circleQuotient_one))

private noncomputable def start (i : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ i
private noncomputable def width (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i / 8

private theorem width_pos (i : ℕ) : 0 < width i := by
  unfold width
  positivity

private theorem start_succ (i : ℕ) : start (i + 1) = start i + 4 * width i := by
  unfold start width
  rw [pow_succ]
  ring

private theorem start_mono : Monotone start := by
  apply monotone_nat_of_le_succ
  intro i
  rw [start_succ]
  linarith [width_pos i]

private theorem start_nonneg (i : ℕ) : 0 ≤ start i :=
  (show start 0 = 0 by norm_num [start]) ▸ start_mono (Nat.zero_le i)

private theorem start_lt_one (i : ℕ) : start i < 1 := by
  unfold start
  have h : 0 < (1 / 2 : ℝ) ^ i := by positivity
  linarith

private noncomputable def dial (i : ℕ) (t : I) : ℝ := ((t : ℝ) - start i) / width i

private theorem dial_continuous (i : ℕ) : Continuous (dial i) :=
  (continuous_subtype_val.sub continuous_const).div_const _

private theorem dial_nonpos {i : ℕ} {t : I} (h : (t : ℝ) ≤ start i) :
    dial i t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (width_pos i).le

private theorem dial_four_le {i : ℕ} {t : I} (h : start (i + 1) ≤ (t : ℝ)) :
    4 ≤ dial i t := by
  apply (le_div_iff₀ (width_pos i)).mpr
  rw [start_succ] at h
  linarith

private theorem dial_pos_time {i : ℕ} {t : I} (h : 0 < dial i t) : start i < (t : ℝ) := by
  by_contra! ht
  exact (not_lt_of_ge (dial_nonpos ht)) h

private theorem dial_lt_four_time {i : ℕ} {t : I} (h : dial i t < 4) :
    (t : ℝ) < start (i + 1) := by
  by_contra! ht
  exact (not_lt_of_ge (dial_four_le ht)) h

private def pairIndex : ℕ ⊕ ℕ → ℕ := Sum.elim id id
private noncomputable def pairOffset : ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private noncomputable def coordinateLift (k : ℕ ⊕ ℕ) : C(I, ℝ) :=
  ⟨fun t ↦ segment (pairOffset k) (dial (pairIndex k) t), by
    exact (clip_continuous.comp ((dial_continuous _).sub continuous_const)).sub
      (clip_continuous.comp (((dial_continuous _).sub continuous_const).sub continuous_const))⟩

private theorem coordinateLift_eq {k : ℕ ⊕ ℕ} {t : I} :
    coordinateLift k t = segment (pairOffset k) (dial (pairIndex k) t) := rfl

private theorem pairOffset_bounds (k : ℕ ⊕ ℕ) : 0 ≤ pairOffset k ∧ pairOffset k ≤ 1 := by
  cases k <;> change _ ∧ _ <;> norm_num [pairOffset]

private theorem coordinateLift_zero_left (k : ℕ ⊕ ℕ) {t : I}
    (h : (t : ℝ) ≤ start (pairIndex k)) : coordinateLift k t = 0 :=
  segment_zero_left ((dial_nonpos h).trans (pairOffset_bounds k).1)

private theorem coordinateLift_zero_right (k : ℕ ⊕ ℕ) {t : I}
    (h : start (pairIndex k + 1) ≤ (t : ℝ)) : coordinateLift k t = 0 :=
  segment_zero_right (le_trans (by linarith [(pairOffset_bounds k).2]) (dial_four_le h))

private theorem coordinateLift_zero (k : ℕ ⊕ ℕ) : coordinateLift k 0 = 0 :=
  coordinateLift_zero_left k (start_nonneg _)

private theorem coordinateLift_one (k : ℕ ⊕ ℕ) : coordinateLift k 1 = 0 :=
  coordinateLift_zero_right k (start_lt_one _).le

private theorem coordinateLift_support (k : ℕ ⊕ ℕ) {t : I}
    (h : coordinateLift k t ≠ 0) :
    start (pairIndex k) < (t : ℝ) ∧ (t : ℝ) < start (pairIndex k + 1) :=
  ⟨lt_of_not_ge (h ∘ coordinateLift_zero_left k),
    lt_of_not_ge (h ∘ coordinateLift_zero_right k)⟩

private theorem coordinateLift_ne_index (k l : ℕ ⊕ ℕ) (hkl : pairIndex k ≠ pairIndex l) (t : I) :
    coordinateLift k t = 0 ∨ coordinateLift l t = 0 := by
  by_contra! h
  have hk := coordinateLift_support k h.1
  have hl := coordinateLift_support l h.2
  rcases lt_or_gt_of_ne hkl with hh | hh
  · exact not_lt_of_ge ((start_mono hh).trans hl.1.le) hk.2
  · exact not_lt_of_ge ((start_mono hh).trans hk.1.le) hl.2

private theorem paired_circle_zero (i : ℕ) (t : I) :
    circleQuotient (coordinateLift (.inl i) t) = 0 ∨
      circleQuotient (coordinateLift (.inr i) t) = 0 := by
  by_contra! h
  simp only [coordinateLift_eq] at h
  have hl := circleQuotient_segment_support h.1
  have hr := circleQuotient_segment_support h.2
  change (0 < dial i t ∧ dial i t < 0 + 1) ∨
    (0 + 2 < dial i t ∧ dial i t < 0 + 3) at hl
  change (1 < dial i t ∧ dial i t < 1 + 1) ∨
    (1 + 2 < dial i t ∧ dial i t < 1 + 3) at hr
  rcases hl with hl | hl <;> rcases hr with hr | hr <;> linarith [hl.1, hl.2, hr.1, hr.2]

private theorem coordinateAxes (t : I) (k l : ℕ ⊕ ℕ) (hkl : k ≠ l) :
    circleQuotient (coordinateLift k t) = 0 ∨ circleQuotient (coordinateLift l t) = 0 := by
  by_cases h : pairIndex k = pairIndex l
  · cases k with
    | inl i =>
      cases l with
      | inl j => exact False.elim (hkl (congrArg Sum.inl h))
      | inr j => exact (show i = j from h) ▸ paired_circle_zero i t
    | inr i =>
      cases l with
      | inl j => exact (show i = j from h) ▸ (paired_circle_zero i t).symm
      | inr j => exact False.elim (hkl (congrArg Sum.inr h))
  · exact (coordinateLift_ne_index k l h t).imp
      (fun hk ↦ by rw [hk]; rfl) (fun hl ↦ by rw [hl]; rfl)

private noncomputable def wildPath : Path (origin : Earring (ℕ ⊕ ℕ)) origin where
  toFun t := ⟨fun k ↦ circleQuotient (coordinateLift k t), coordinateAxes t⟩
  continuous_toFun := (continuous_pi (fun k ↦
    circleQuotient.continuous.comp (coordinateLift k).continuous)).subtype_mk _
  source' := by
    apply Subtype.ext
    funext k
    change circleQuotient (coordinateLift k 0) = 0
    rw [coordinateLift_zero]
    rfl
  target' := by
    apply Subtype.ext
    funext k
    change circleQuotient (coordinateLift k 1) = 0
    rw [coordinateLift_one]
    rfl

private theorem lift_wildPath (k : ℕ ⊕ ℕ) :
    liftCircle (coordPath k wildPath) = coordinateLift k := by
  symm
  exact (circle_covering.eq_liftPath_iff' _).mpr ⟨rfl, coordinateLift_zero k⟩

private theorem phase_latticePath_zero {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p : Path (origin : Earring ι) origin) (t : I)
    (h : (liftCircle (coordPath i p) t) * (liftCircle (coordPath j p) t) = 0) :
    phasePath i j hij p t = 0 := by
  classical
  change phase (latticePath i j hij p t) = 0
  unfold phase
  split_ifs
  · exact congrArg circleQuotient h
  · rfl

private theorem wildPhase_offDiagonal (i j : ℕ) (hij : i ≠ j) :
    liftCircle (phasePath (Sum.inl (β := ℕ) i) (Sum.inr j) (fun h ↦ nomatch h) wildPath) 1 = 0 := by
  have he : ∀ t, phasePath (Sum.inl (β := ℕ) i) (Sum.inr j) (fun h ↦ nomatch h) wildPath t = 0 := by
    intro t
    apply phase_latticePath_zero
    rw [lift_wildPath, lift_wildPath]
    rcases coordinateLift_ne_index (.inl i) (.inr j) hij t with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  rw [liftCircle_const _ he]
  rfl

private theorem segment_phase (x : ℝ) (p : LatticeAxes)
    (hx : p.val.1 = segment 0 x) (hy : p.val.2 = segment 1 x) :
    phase p = circleQuotient (clip (x - 1)) := by
  classical
  rcases le_or_gt x 1 with h₁ | h₁
  · have h : p.val.2 = 0 := hy.trans (segment_zero_left h₁)
    rw [phase_horizontal p (by rw [h]; rfl), clip_zero (by linarith)]
    rfl
  rcases le_or_gt x 2 with h₂ | h₂
  · have h : p.val.1 = 1 := hx.trans (segment_one (by linarith) (by linarith))
    have hz : clip (x - 1 - 2) = 0 := clip_zero (by linarith)
    rw [phase, h, if_pos circleQuotient_one, one_mul, hy, segment, hz, sub_zero]
  rw [clip_one (by linarith), circleQuotient_one, phase]
  split_ifs
  · rcases le_or_gt 3 x with h₃ | h₃
    · rw [hx, segment_zero_right (by linarith), zero_mul]
      rfl
    · have hw : p.val.2 = 1 := hy.trans (segment_one (by linarith) (by linarith))
      rw [hw, mul_one]
      assumption
  · rfl

private noncomputable def phaseLift (i : ℕ) : C(I, ℝ) :=
  ⟨fun t ↦ clip (dial i t - 1), clip_continuous.comp ((dial_continuous i).sub continuous_const)⟩

private theorem wildPhase_diagonal (i : ℕ) :
    liftCircle (phasePath (Sum.inl (β := ℕ) i) (Sum.inr i) (fun h ↦ nomatch h) wildPath) 1 = 1 := by
  have he : liftCircle (phasePath (Sum.inl (β := ℕ) i) (Sum.inr i)
      (fun h ↦ nomatch h) wildPath) = phaseLift i := by
    symm
    apply (circle_covering.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      let p := latticePath (Sum.inl (β := ℕ) i) (Sum.inr i)
        (fun h ↦ nomatch h) wildPath t
      change circleQuotient (clip (dial i t - 1)) = phase p
      symm
      apply segment_phase (dial i t) p
      · change liftCircle (coordPath (.inl i) wildPath) t = _
        rw [lift_wildPath]
        rfl
      · change liftCircle (coordPath (.inr i) wildPath) t = _
        rw [lift_wildPath]
        rfl
    · change clip (dial i 0 - 1) = 0
      exact clip_zero (by linarith [dial_nonpos (t := (0 : I)) (start_nonneg i)])
  rw [he]
  change clip (dial i 1 - 1) = 1
  exact clip_one (by linarith [dial_four_le (t := (1 : I)) (start_lt_one (i + 1)).le])

private noncomputable def reflectPath {κ : Type*}
    (p : Path (origin : Earring κ) origin) : Path (origin : Earring κ) origin where
  toContinuousMap := reflect.comp p.toContinuousMap
  source' := by
    change reflect (p 0) = origin
    rw [p.source]
    exact Subtype.ext neg_zero
  target' := by
    change reflect (p 1) = origin
    rw [p.target]
    exact Subtype.ext neg_zero

private theorem liftCircle_reflect {κ : Type*} (i : κ)
    (p : Path (origin : Earring κ) origin) :
    liftCircle (coordPath i (reflectPath p)) = -liftCircle (coordPath i p) := by
  symm
  apply (circle_covering.eq_liftPath_iff' _).mpr
  constructor
  · funext t
    change circleQuotient (-liftCircle (coordPath i p) t) = -coordPath i p t
    rw [circleQuotient_neg, liftCircle_apply]
  · change -liftCircle (coordPath i p) 0 = 0
    rw [liftCircle_zero, neg_zero]

private theorem phasePath_reflect {κ : Type*} (i j : κ) (hij : i ≠ j)
    (p : Path (origin : Earring κ) origin) :
    phasePath i j hij (reflectPath p) = phasePath i j hij p := by
  classical
  ext t
  change phase (latticePath i j hij (reflectPath p) t) = phase (latticePath i j hij p t)
  unfold phase
  change (if circleQuotient (liftCircle (coordPath i (reflectPath p)) t) = 0 then
    circleQuotient (liftCircle (coordPath i (reflectPath p)) t *
      liftCircle (coordPath j (reflectPath p)) t) else 0) = _
  rw [liftCircle_reflect, liftCircle_reflect]
  change (if circleQuotient (-liftCircle (coordPath i p) t) = 0 then
    circleQuotient ((-liftCircle (coordPath i p) t) * (-liftCircle (coordPath j p) t)) else 0) = _
  rw [neg_mul_neg, circleQuotient_neg]
  change (if -circleQuotient (liftCircle (coordPath i p) t) = 0 then _ else 0) =
    (if circleQuotient (liftCircle (coordPath i p) t) = 0 then _ else 0)
  simp only [neg_eq_zero]
  split_ifs <;> rfl

private theorem pathArea_wild (n : ℕ) :
    pathArea (Fin.val : Fin n → ℕ) wildPath = ⟨0, 1⟩ := by
  apply Area.ext'
  · funext i
    exact (congrArg (fun f : C(I, ℝ) ↦ f 1) (lift_wildPath _)).trans (coordinateLift_one _)
  · ext i j
    change liftCircle (phasePath (Sum.inl (β := ℕ) (i : ℕ)) (Sum.inr (j : ℕ)) _
      wildPath) 1 = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [Matrix.one_apply]
    split_ifs with h
    · subst j
      exact wildPhase_diagonal _
    · exact wildPhase_offDiagonal _ _ (fun hh ↦ h (Fin.ext hh))

private theorem pathArea_reflected_wild (n : ℕ) :
    pathArea (Fin.val : Fin n → ℕ) (reflectPath wildPath) = ⟨0, 1⟩ := by
  rw [← pathArea_wild n]
  apply Area.ext'
  · funext i
    change liftCircle (coordPath _ (reflectPath wildPath)) 1 = liftCircle (coordPath _ wildPath) 1
    rw [liftCircle_reflect, lift_wildPath]
    change -coordinateLift _ 1 = coordinateLift _ 1
    rw [coordinateLift_one, neg_zero]
  · ext i j
    simp only [pathArea, phasePath_reflect]

private noncomputable def wildClass : EarringLoops ℕ := by
  let p : EarringLoops ℕ := Path.Homotopic.Quotient.mk wildPath
  let q : EarringLoops ℕ := Path.Homotopic.Quotient.mk (reflectPath wildPath)
  exact p * q

private theorem loopArea_wild (n : ℕ) :
    loopArea (Fin.val : Fin n → ℕ) wildClass = ⟨0, (-2 : ℝ) • 1⟩ := by
  let p : EarringLoops ℕ := Path.Homotopic.Quotient.mk wildPath
  let q : EarringLoops ℕ := Path.Homotopic.Quotient.mk (reflectPath wildPath)
  change loopArea _ (p * q) = _
  rw [map_mul]
  change (pathArea (Fin.val : Fin n → ℕ) wildPath)⁻¹ *
    (pathArea (Fin.val : Fin n → ℕ) (reflectPath wildPath))⁻¹ = _
  rw [pathArea_wild, pathArea_reflected_wild]
  apply Area.ext'
  · change -(0 : Fin n ⊕ Fin n → ℝ) + -0 = 0
    simp
  · change -(1 : Matrix (Fin n) (Fin n) ℝ) + twist 0 0 +
      (-1 + twist 0 0) + twist (-0) (-0) = (-2 : ℝ) • 1
    simp only [twist_zero_left, add_zero, neg_zero]
    module

private theorem wildClass_power_not_mem_commutator (r : ℕ) (hr : r ≠ 0) :
    wildClass ^ r ∉ commutator (EarringLoops ℕ) := by
  refine not_power_mem_commutator wildClass (fun n ↦ loopArea (Fin.val : Fin n → ℕ))
    ?_ (-2) (by norm_num) ?_ r hr
  · intro n
    rw [loopArea_wild]
  · intro n
    rw [loopArea_wild]


private theorem reflect_origin {κ : Type*} : reflect (origin : Earring κ) = origin :=
  Subtype.ext neg_zero

private noncomputable def reflectLoops : EarringLoops ℕ →* EarringLoops ℕ :=
  FundamentalGroup.mapOfEq reflect reflect_origin

private theorem reflectLoops_mk (p : Path (origin : Earring (ℕ ⊕ ℕ)) origin) :
    reflectLoops (Path.Homotopic.Quotient.mk p) =
      (Path.Homotopic.Quotient.mk (reflectPath p) : EarringLoops ℕ) := by
  rw [reflectLoops, FundamentalGroup.mapOfEq_apply]
  congr 1

private theorem reflectLoops_involution : Function.Involutive reflectLoops := by
  intro g
  induction g using Quotient.inductionOn with
  | h p =>
    change reflectLoops (reflectLoops (Path.Homotopic.Quotient.mk p)) =
      (Path.Homotopic.Quotient.mk p : EarringLoops ℕ)
    rw [reflectLoops_mk, reflectLoops_mk]
    congr 1
    ext t i
    change -(-(p t).val i) = (p t).val i
    exact neg_neg _

private abbrev RationalLoops := DivisibleHull (Additive (Abelianization (EarringLoops ℕ)))

private noncomputable def rationalLoop (g : EarringLoops ℕ) : RationalLoops :=
  DivisibleHull.coe (Additive.ofMul (Abelianization.of g))

private theorem rationalLoop_mul (g h : EarringLoops ℕ) :
    rationalLoop (g * h) = rationalLoop g + rationalLoop h := by
  unfold rationalLoop
  rw [map_mul]
  exact DivisibleHull.coe_add

private theorem rationalLoop_wild_ne_zero : rationalLoop wildClass ≠ 0 := by
  intro h
  have he : DivisibleHull.mk (Additive.ofMul (Abelianization.of wildClass)) 1 =
      DivisibleHull.mk 0 1 := h.trans (DivisibleHull.mk_zero 1).symm
  obtain ⟨r, hr⟩ := DivisibleHull.mk_eq_mk.mp he
  have hr' : (r : ℕ) • Additive.ofMul (Abelianization.of wildClass) = 0 := by
    simpa using hr
  have hk : Abelianization.of (wildClass ^ (r : ℕ)) = 1 := by
    rw [map_pow]
    exact congrArg Additive.toMul hr'
  apply wildClass_power_not_mem_commutator (r : ℕ) r.pos.ne'
  rw [← Abelianization.ker_of]
  exact hk

private theorem exists_reflection_invariant_character :
    ∃ φ : EarringLoops ℕ →* Multiplicative ℚ,
      (∀ p, φ (reflectLoops p) = φ p) ∧ φ wildClass ≠ 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ rationalLoop_wild_ne_zero
  let φ : EarringLoops ℕ →* Multiplicative ℚ :=
    { toFun := fun p ↦ Multiplicative.ofAdd (f (rationalLoop p + rationalLoop (reflectLoops p)))
      map_one' := by
        rw [map_one]
        have h : rationalLoop (1 : EarringLoops ℕ) = 0 := by
          unfold rationalLoop
          rw [map_one]
          exact DivisibleHull.mk_zero 1
        rw [h, add_zero, map_zero]
        rfl
      map_mul' := fun x y ↦ by
        simp only [map_mul, rationalLoop_mul, map_add]
        apply congrArg Multiplicative.ofAdd
        simp only [toAdd_ofAdd]
        ac_rfl }
  refine ⟨φ, fun p ↦ ?_, ?_⟩
  · change Multiplicative.ofAdd (f (rationalLoop (reflectLoops p) +
      rationalLoop (reflectLoops (reflectLoops p)))) =
      Multiplicative.ofAdd (f (rationalLoop p + rationalLoop (reflectLoops p)))
    rw [reflectLoops_involution p, add_comm]
  · let p : EarringLoops ℕ := Path.Homotopic.Quotient.mk wildPath
    let q : EarringLoops ℕ := Path.Homotopic.Quotient.mk (reflectPath wildPath)
    have hp : reflectLoops p = q := reflectLoops_mk _
    have hq : reflectLoops q = p := hp ▸ reflectLoops_involution p
    have hw : wildClass = p * q := rfl
    have h : f (rationalLoop (reflectLoops wildClass)) = 1 := by
      rw [hw, map_mul, hp, hq, rationalLoop_mul, add_comm, ← rationalLoop_mul, ← hw, hf]
    change Multiplicative.ofAdd (f (rationalLoop wildClass +
      rationalLoop (reflectLoops wildClass))) ≠ 1
    rw [map_add, hf, h]
    exact fun h ↦ (by norm_num : (1 : ℚ) + 1 ≠ 0) (congrArg Multiplicative.toAdd h)

private theorem circleQuotient_norm (a : Circle) :
    circleQuotient ‖a‖ = a ∨ circleQuotient ‖a‖ = -a := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  change circleQuotient ‖(x : UnitAddCircle)‖ = circleQuotient x ∨
    circleQuotient ‖(x : UnitAddCircle)‖ = -circleQuotient x
  have h : circleQuotient (x - (round x : ℤ)) = circleQuotient x := by
    simpa only [Int.cast_neg, sub_eq_add_neg] using circleQuotient_add_int x (-round x)
  rw [UnitAddCircle.norm_eq]
  rcases le_or_gt 0 (x - (round x : ℤ)) with hn | hn
  · exact Or.inl (by rw [abs_of_nonneg hn, h])
  · exact Or.inr (by rw [abs_of_neg hn, circleQuotient_neg, h])

private abbrev EarringOrbits (κ : Type*) :=
  Quotient (MulAction.orbitRel ℤˣ (Earring κ))

private noncomputable def scaleNorm {κ : Type*} (t : ℝ) (p : Earring κ) : Earring κ :=
  ⟨fun i ↦ circleQuotient (t * ‖p.val i‖), fun i j hij ↦
    (p.property i j hij).imp (fun hi ↦ by simp [hi]; rfl) (fun hj ↦ by simp [hj]; rfl)⟩

private theorem scaleNorm_continuous {κ : Type*} : Continuous (fun tp : ℝ × Earring κ ↦
    scaleNorm tp.1 tp.2) :=
  (continuous_pi fun i ↦ circleQuotient.continuous.comp
    (continuous_fst.mul (((continuous_apply i).comp continuous_subtype_val).comp
      continuous_snd).norm)).subtype_mk _

private theorem scaleNorm_smul {κ : Type*} (t : ℝ) (p : Earring κ) (g : ℤˣ) :
    scaleNorm t (g • p) = scaleNorm t p := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul]
  · rw [smul_reflect]
    apply Subtype.ext
    funext i
    change circleQuotient (t * ‖-p.val i‖) = _
    rw [norm_neg]
    rfl

private theorem scaleNorm_origin {κ : Type*} (p : Earring κ) : scaleNorm 0 p = origin := by
  apply Subtype.ext
  funext i
  change circleQuotient (0 * ‖p.val i‖) = 0
  rw [zero_mul]
  rfl

private theorem scaleNorm_orbit {κ : Type*} (p : Earring κ) :
    Quotient.mk (MulAction.orbitRel ℤˣ (Earring κ)) (scaleNorm 1 p) = Quotient.mk _ p := by
  classical
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  by_cases h : ∃ i, p.val i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : κ) (hij : i ≠ j) := (p.property i j hij).resolve_left hi
    rcases circleQuotient_norm (p.val i) with hn | hn
    · refine ⟨1, ?_⟩
      rw [one_smul]
      apply Subtype.ext
      funext j
      change p.val j = circleQuotient (1 * ‖p.val j‖)
      rw [one_mul]
      by_cases hij : i = j
      · subst j
        exact hn.symm
      · rw [hz j hij, norm_zero]
        rfl
    · refine ⟨-1, ?_⟩
      rw [smul_reflect]
      apply Subtype.ext
      funext j
      change -p.val j = circleQuotient (1 * ‖p.val j‖)
      rw [one_mul]
      by_cases hij : i = j
      · subst j
        exact hn.symm
      · rw [hz j hij, norm_zero, neg_zero]
        rfl
  · push_neg at h
    refine ⟨1, ?_⟩
    rw [one_smul]
    apply Subtype.ext
    funext j
    change p.val j = circleQuotient (1 * ‖p.val j‖)
    rw [h, norm_zero, mul_zero]
    rfl

private theorem scaleNorm_respects {κ : Type*} (t : ℝ) (p q : Earring κ)
    (h : MulAction.orbitRel ℤˣ (Earring κ) p q) : scaleNorm t p = scaleNorm t q := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  exact scaleNorm_smul t q g

private theorem EarringOrbits_contractible (κ : Type*) : ContractibleSpace (EarringOrbits κ) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  let center : EarringOrbits κ := Quotient.mk _ origin
  refine ⟨center, ⟨?_⟩⟩
  let H : I × EarringOrbits κ → EarringOrbits κ := fun tq ↦
    tq.2.lift (fun p ↦ Quotient.mk _ (scaleNorm (1 - (tq.1 : ℝ)) p))
      (fun p q h ↦ congrArg (Quotient.mk _) (scaleNorm_respects _ p q h))
  refine
    { toFun := H
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    exact continuous_quotient_mk'.comp (scaleNorm_continuous.comp
      ((continuous_const.sub continuous_fst.subtype_val).prodMk continuous_snd))
  · intro q
    induction q using Quotient.inductionOn with
    | h p =>
      change Quotient.mk _ (scaleNorm (1 - ((0 : I) : ℝ)) p) = Quotient.mk _ p
      change Quotient.mk _ (scaleNorm (1 - 0) p) = Quotient.mk _ p
      rw [sub_zero, scaleNorm_orbit]
  · intro q
    induction q using Quotient.inductionOn with
    | h p =>
      change Quotient.mk _ (scaleNorm (1 - ((1 : I) : ℝ)) p) = Quotient.mk _ origin
      change Quotient.mk _ (scaleNorm (1 - 1) p) = Quotient.mk _ origin
      rw [sub_self, scaleNorm_origin]


private abbrev FreeSpace := {x : ℕ → ℝ // x ≠ 0}

private def shiftSeq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private theorem shiftSeq_continuous : Continuous shiftSeq := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

private theorem shiftSeq_ne_zero {x : ℕ → ℝ} (hx : x ≠ 0) : shiftSeq x ≠ 0 := by
  intro h
  apply hx
  funext n
  exact congrFun h (n + 1)

private noncomputable def basisSeq : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

private noncomputable def freeCenter : FreeSpace :=
  ⟨basisSeq, fun h ↦ one_ne_zero (congrFun h 0)⟩

private instance : MulAction ℤˣ FreeSpace where
  smul g x := ⟨(g : ℤ) • x.val, by
    rcases Int.units_eq_one_or g with rfl | rfl
    · change (1 : ℤ) • x.val ≠ 0
      simpa only [one_zsmul] using x.property
    · change (-1 : ℤ) • x.val ≠ 0
      simpa only [neg_one_zsmul, neg_ne_zero] using x.property⟩
  one_smul x := Subtype.ext (one_zsmul _)
  mul_smul g h x := Subtype.ext (mul_zsmul _ _ _)

private theorem free_smul_neg (x : FreeSpace) : ((-1 : ℤˣ) • x).val = -x.val :=
  neg_one_zsmul _

private instance : ContinuousConstSMul ℤˣ FreeSpace where
  continuous_const_smul g := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa only [one_smul] using (continuous_id' : Continuous (id : FreeSpace → FreeSpace))
    · apply continuous_induced_rng.mpr
      change Continuous (fun x : FreeSpace ↦ ((-1 : ℤˣ) • x).val)
      simp only [free_smul_neg]
      exact continuous_subtype_val.neg

private theorem free_smul_eq (g : ℤˣ) (x : FreeSpace) (h : g • x = x) : g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exfalso
    apply x.property
    have hx : -x.val = x.val := (free_smul_neg x).symm.trans (congrArg Subtype.val h)
    funext n
    have hxn : -x.val n = x.val n := congrFun hx n
    change x.val n = 0
    linarith

private instance {κ : Type*} : IsCancelSMul ℤˣ (FreeSpace × Earring κ) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g p hp ↦ free_smul_eq g p.1 (congrArg Prod.fst hp))

open scoped Topology in
private theorem free_earring_covering (κ : Type*) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ (FreeSpace × Earring κ))) := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  let T := FreeSpace × Earring κ
  let f : T → Quotient (MulAction.orbitRel ℤˣ T) := Quotient.mk _
  have hd (p : T) : ∃ U ∈ 𝓝 p, ∀ g : ℤˣ, ((g • ·) '' U ∩ U).Nonempty → g • p = p := by
    have hp : ∃ i, p.1.val i ≠ 0 := by
      by_contra! h
      exact p.1.property (funext h)
    obtain ⟨i, hi⟩ := hp
    let U : Set T := {q | 0 < p.1.val i * q.1.val i}
    have hU : IsOpen U := isOpen_lt continuous_const
      (continuous_const.mul ((continuous_apply i).comp continuous_fst.subtype_val))
    refine ⟨U, hU.mem_nhds (mul_self_pos.mpr hi), ?_⟩
    intro g hg
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ _
    · obtain ⟨r, ⟨q, hq, rfl⟩, hr⟩ := hg
      change 0 < p.1.val i * q.1.val i at hq
      change 0 < p.1.val i * (((-1 : ℤˣ) • q.1).val i) at hr
      rw [free_smul_neg, Pi.neg_apply, mul_neg] at hr
      linarith
  have hu : f '' {e | MulAction.stabilizer ℤˣ e = ⊥} = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      exact ⟨p, (Subgroup.eq_bot_iff_forall _).mpr (fun g hg ↦
        free_smul_eq g p.1 (congrArg Prod.fst hg)), rfl⟩
  rw [← hu]
  exact isQuotientMap_quotient_mk'.isCoveringMapOn_of_smul_disjoint Quotient.eq'' hd

private noncomputable def shiftFree : C(FreeSpace, FreeSpace) :=
  ⟨fun x ↦ ⟨shiftSeq x.val, shiftSeq_ne_zero x.property⟩,
    (shiftSeq_continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem mix_shift_ne_zero (t : I) (x : FreeSpace) :
    (1 - (t : ℝ)) • x.val + (t : ℝ) • shiftSeq x.val ≠ 0 := by
  intro h
  by_cases ht : (t : ℝ) = 1
  · apply shiftSeq_ne_zero x.property
    simpa [ht] using h
  · have h₁ : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    apply x.property
    funext n
    change x.val n = 0
    induction n with
    | zero =>
      have h₀ : (1 - (t : ℝ)) * x.val 0 = 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, shiftSeq, smul_eq_mul] using congrFun h 0
      exact (mul_eq_zero.mp h₀).resolve_left h₁
    | succ n ih =>
      have hn : (1 - (t : ℝ)) * x.val (n + 1) = 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, shiftSeq, smul_eq_mul, ih] using congrFun h (n + 1)
      exact (mul_eq_zero.mp hn).resolve_left h₁

private theorem mix_center_ne_zero (t : I) (x : FreeSpace) :
    (1 - (t : ℝ)) • shiftSeq x.val + (t : ℝ) • basisSeq ≠ 0 := by
  intro h
  by_cases ht : (t : ℝ) = 0
  · apply shiftSeq_ne_zero x.property
    simpa [ht] using h
  · apply ht
    simpa [Pi.add_apply, Pi.smul_apply, shiftSeq, basisSeq, smul_eq_mul] using congrFun h 0

private noncomputable def shiftHomotopy : (ContinuousMap.id FreeSpace).Homotopy shiftFree where
  toFun q := ⟨(1 - (q.1 : ℝ)) • q.2.val + (q.1 : ℝ) • shiftSeq q.2.val,
    mix_shift_ne_zero q.1 q.2⟩
  continuous_toFun :=
    (((continuous_const.sub continuous_fst.subtype_val).smul continuous_snd.subtype_val).add
      (continuous_fst.subtype_val.smul (shiftSeq_continuous.comp continuous_snd.subtype_val))).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • x.val + ((0 : I) : ℝ) • shiftSeq x.val = x.val
    simp
  map_one_left x := by
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) • x.val + ((1 : I) : ℝ) • shiftSeq x.val = shiftSeq x.val
    simp

private noncomputable def centerHomotopy : shiftFree.Homotopy (ContinuousMap.const _ freeCenter) where
  toFun q := ⟨(1 - (q.1 : ℝ)) • shiftSeq q.2.val + (q.1 : ℝ) • basisSeq,
    mix_center_ne_zero q.1 q.2⟩
  continuous_toFun :=
    (((continuous_const.sub continuous_fst.subtype_val).smul
      (shiftSeq_continuous.comp continuous_snd.subtype_val)).add
      (continuous_fst.subtype_val.smul continuous_const)).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • shiftSeq x.val + ((0 : I) : ℝ) • basisSeq = shiftSeq x.val
    simp
  map_one_left x := by
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) • shiftSeq x.val + ((1 : I) : ℝ) • basisSeq = basisSeq
    simp

private theorem FreeSpace_contractible : ContractibleSpace FreeSpace :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨freeCenter, ⟨shiftHomotopy.trans centerHomotopy⟩⟩


private def JoinRel (A B : Type*) : Setoid (I × A × B) where
  r p q := p.1 = q.1 ∧ (p.1 ≠ 0 → p.2.1 = q.2.1) ∧ (p.1 ≠ 1 → p.2.2 = q.2.2)
  iseqv :=
    { refl := fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      symm := fun ⟨h, h₀, h₁⟩ ↦ ⟨h.symm, fun k ↦ (h₀ (h ▸ k)).symm,
        fun k ↦ (h₁ (h ▸ k)).symm⟩
      trans := fun ⟨h, h₀, h₁⟩ ⟨g, g₀, g₁⟩ ↦
        ⟨h.trans g, fun k ↦ (h₀ k).trans (g₀ (h ▸ k)),
          fun k ↦ (h₁ k).trans (g₁ (h ▸ k))⟩ }

private abbrev Join (A B : Type*) := Quotient (JoinRel A B)

private def joinPoint {A B : Type*} (t : I) (a : A) (b : B) : Join A B :=
  Quotient.mk _ (t, a, b)

private theorem joinPoint_eq {A B : Type*} {s t : I} {a a' : A} {b b' : B}
    (ht : s = t) (ha : s ≠ 0 → a = a') (hb : s ≠ 1 → b = b') :
    joinPoint s a b = joinPoint t a' b' :=
  Quotient.sound ⟨ht, ha, hb⟩

private theorem joinMap_respects {A B C D : Type*} (f : A → C) (g : B → D)
    (p q : I × A × B) (h : (JoinRel A B).r p q) :
    joinPoint p.1 (f p.2.1) (g p.2.2) = joinPoint q.1 (f q.2.1) (g q.2.2) :=
  joinPoint_eq h.1 (fun k ↦ congrArg f (h.2.1 k)) (fun k ↦ congrArg g (h.2.2 k))

private def joinMap {A B C D : Type*} (f : A → C) (g : B → D) (x : Join A B) : Join C D :=
  x.lift (fun (p : I × A × B) ↦ joinPoint p.1 (f p.2.1) (g p.2.2)) (joinMap_respects f g)

private theorem joinMap_continuous {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {f : A → C} {g : B → D} (hf : Continuous f) (hg : Continuous g) :
    Continuous (joinMap f g) :=
  (continuous_quotient_mk'.comp (continuous_fst.prodMk
    ((hf.comp continuous_snd.fst).prodMk (hg.comp continuous_snd.snd)))).quotient_lift _

private instance {G A B : Type*} [Group G] [MulAction G A] [MulAction G B] :
    MulAction G (Join A B) where
  smul g := joinMap (g • ·) (g • ·)
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h p =>
      change joinPoint p.1 (1 • p.2.1) (1 • p.2.2) = joinPoint p.1 p.2.1 p.2.2
      rw [one_smul, one_smul]
  mul_smul g h x := by
    induction x using Quotient.inductionOn with
    | h p =>
      change joinPoint p.1 ((g * h) • p.2.1) ((g * h) • p.2.2) =
        joinPoint p.1 (g • h • p.2.1) (g • h • p.2.2)
      rw [mul_smul, mul_smul]

private instance {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]
    [TopologicalSpace A] [TopologicalSpace B]
    [ContinuousConstSMul G A] [ContinuousConstSMul G B] : ContinuousConstSMul G (Join A B) where
  continuous_const_smul g :=
    joinMap_continuous (continuous_const_smul g) (continuous_const_smul g)

private theorem join_contractible {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] (b₀ : B) : ContractibleSpace (Join A B) := by
  obtain ⟨a₀, ⟨ha⟩⟩ := id_nullhomotopic A
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨joinPoint 1 a₀ b₀, ⟨?_⟩⟩
  let k : C(Join A B, Join A B) :=
    ⟨joinMap (fun _ ↦ a₀) id, joinMap_continuous continuous_const continuous_id⟩
  let H : (ContinuousMap.id (Join A B)).Homotopy k :=
    { toFun := fun tv ↦ joinMap (fun a ↦ ha (tv.1, a)) id tv.2
      continuous_toFun := by
        apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
        exact continuous_quotient_mk'.comp (continuous_snd.fst.prodMk
          ((ha.continuous.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk
            continuous_snd.snd.snd))
      map_zero_left := by
        intro x
        induction x using Quotient.inductionOn with
        | h p =>
          change joinPoint p.1 (ha (0, p.2.1)) p.2.2 = joinPoint p.1 p.2.1 p.2.2
          rw [ha.apply_zero]
          rfl
      map_one_left := by
        intro x
        induction x using Quotient.inductionOn with
        | h p =>
          change joinPoint p.1 (ha (1, p.2.1)) p.2.2 = joinPoint p.1 a₀ p.2.2
          rw [ha.apply_one]
          rfl }
  let J : k.Homotopy (ContinuousMap.const _ (joinPoint 1 a₀ b₀)) :=
    { toFun := fun ⟨s, x⟩ ↦ x.lift
        (fun (p : I × A × B) ↦ joinPoint (unitInterval.symm ((unitInterval.symm s) * (unitInterval.symm p.1))) a₀ p.2.2)
        (fun (p q : I × A × B) (h : (JoinRel A B).r p q) ↦ joinPoint_eq (congrArg (fun t : I ↦ unitInterval.symm (unitInterval.symm s * unitInterval.symm t)) h.1)
          (fun _ ↦ rfl)
          (fun hn ↦ h.2.2 (fun h₁ ↦ hn (by simp [h₁]))))
      continuous_toFun := by
        apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
        exact continuous_quotient_mk'.comp
          ((unitInterval.continuous_symm.comp
            ((unitInterval.continuous_symm.comp continuous_fst).mul
              (unitInterval.continuous_symm.comp continuous_snd.fst))).prodMk
            (continuous_const.prodMk continuous_snd.snd.snd))
      map_zero_left := by
        intro x
        induction x using Quotient.inductionOn with
        | h p =>
          change joinPoint (unitInterval.symm (unitInterval.symm 0 * unitInterval.symm p.1)) a₀ p.2.2 =
            joinPoint p.1 a₀ p.2.2
          simp
      map_one_left := by
        intro x
        induction x using Quotient.inductionOn with
        | h p =>
          change joinPoint (unitInterval.symm (unitInterval.symm 1 * unitInterval.symm p.1)) a₀ p.2.2 =
            joinPoint 1 a₀ b₀
          simp only [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]
          exact joinPoint_eq rfl (fun _ ↦ rfl) (fun h ↦ (h rfl).elim) }
  exact H.trans J

private theorem join_height_respects {κ : Type*}
    (p q : I × FreeSpace × Earring κ) (h : (JoinRel FreeSpace (Earring κ)).r p q) :
    ((p.1 : ℝ), (((p.1 : ℝ) • p.2.1.val), fun i a ↦ (1 - (p.1 : ℝ)) * dist (p.2.2.val i) a)) =
      ((q.1 : ℝ), (((q.1 : ℝ) • q.2.1.val), fun i a ↦ (1 - (q.1 : ℝ)) * dist (q.2.2.val i) a)) := by
  apply Prod.ext (congrArg Subtype.val h.1)
  apply Prod.ext
  · rw [← h.1]
    by_cases hp : p.1 = 0
    · simp [hp]
    · rw [h.2.1 hp]
  · rw [← h.1]
    by_cases hp : p.1 = 1
    · simp [hp]
    · rw [h.2.2 hp]

private noncomputable def joinCoordinates {κ : Type*} :
    Join FreeSpace (Earring κ) → ℝ × (ℕ → ℝ) × (κ → Circle → ℝ) :=
  Quotient.lift (fun p ↦
    ((p.1 : ℝ), (((p.1 : ℝ) • p.2.1.val), fun i a ↦ (1 - (p.1 : ℝ)) * dist (p.2.2.val i) a)))
      join_height_respects

private theorem joinCoordinates_continuous {κ : Type*} :
    Continuous (joinCoordinates (κ := κ)) := by
  apply Continuous.quotient_lift
  refine continuous_fst.subtype_val.prodMk
    ((continuous_fst.subtype_val.smul continuous_snd.fst.subtype_val).prodMk ?_)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  refine (continuous_const.sub continuous_fst.subtype_val).mul
    ((((continuous_apply i).comp continuous_snd.snd.subtype_val)).dist continuous_const)

private theorem joinCoordinates_injective {κ : Type*} :
    Function.Injective (joinCoordinates (κ := κ)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q he
  have ht : p.1 = q.1 := Subtype.ext (congrArg Prod.fst he)
  refine Quotient.sound ⟨ht, ?_, ?_⟩
  · intro hp
    have he' : (p.1 : ℝ) • p.2.1.val = (p.1 : ℝ) • q.2.1.val := by
      exact (show (p.1 : ℝ) • p.2.1.val = (q.1 : ℝ) • q.2.1.val from
        congrArg (fun r ↦ r.2.1) he).trans (by rw [ht])
    apply Subtype.ext
    apply smul_right_injective _ (fun h ↦ hp (Subtype.ext h))
    exact he'
  · intro hp
    apply Subtype.ext
    funext i
    have hh : (1 - (p.1 : ℝ)) * dist (p.2.2.val i) (p.2.2.val i) =
        (1 - (q.1 : ℝ)) * dist (q.2.2.val i) (p.2.2.val i) :=
      congrArg (fun r ↦ r.2.2 i (p.2.2.val i)) he
    rw [← ht, dist_self, mul_zero] at hh
    have hr : (1 - (p.1 : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hp (Subtype.ext h.symm))
    exact (dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hr)).symm

private instance {κ : Type*} : T2Space (Join FreeSpace (Earring κ)) :=
  T2Space.of_injective_continuous joinCoordinates_injective joinCoordinates_continuous

private abbrev CounterexampleSpace := Join FreeSpace (Earring (ℕ ⊕ ℕ))

private theorem counterexample_contractible : ContractibleSpace CounterexampleSpace := by
  letI : ContractibleSpace FreeSpace := FreeSpace_contractible
  exact join_contractible origin

private theorem counterexample_proper [TopologicalSpace ℤˣ] [DiscreteTopology ℤˣ] :
    ProperSMul ℤˣ CounterexampleSpace :=
  proper_of_finite

open CategoryTheory Opposite AlgebraicTopology OMA.S_mo_285804
open scoped BigOperators

private noncomputable def weightPrefix {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), w i

private theorem weightPrefix_zero {n : ℕ} (w : Fin n → ℝ) :
    weightPrefix w 0 = 0 := by simp [weightPrefix]

private theorem weightPrefix_succ {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    weightPrefix w (i.val + 1) = weightPrefix w i.val + w i := by
  classical
  have h : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  rw [weightPrefix, h, Finset.sum_insert (by simp), add_comm]
  rfl

private theorem weightPrefix_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Monotone (weightPrefix w) := by
  intro k l h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi ↦ hi.trans_le h
  · exact fun i _ _ ↦ hw i

private noncomputable def clippedWeight {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  min s (weightPrefix w (i.val + 1)) - min s (weightPrefix w i.val)

private theorem weightPrefix_clipped {n : ℕ} (s : ℝ) (w : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) :
    weightPrefix (clippedWeight s w) k = min s (weightPrefix w k) - min s 0 := by
  induction k with
  | zero => simp [weightPrefix_zero]
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    rw [show k = i.val from rfl, weightPrefix_succ, ih (by omega)]
    unfold clippedWeight
    ring

private theorem exists_cut {n : ℕ} (p : Fin n → Prop) (hp : ∀ i j, i ≤ j → p j → p i) :
    ∃ k ≤ n, ∀ i : Fin n, p i ↔ i.val < k := by
  classical
  let S := Finset.univ.filter (fun i : Fin n ↦ ¬ p i)
  by_cases h : S.Nonempty
  · let i := S.min' h
    have hi : ¬ p i := (Finset.mem_filter.mp (S.min'_mem h)).2
    refine ⟨i.val, i.isLt.le, fun j ↦ ⟨fun hj ↦ ?_, fun hji ↦ ?_⟩⟩
    · by_contra! hn
      exact hi (hp i j hn hj)
    · by_contra! hn
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      exact (not_lt_of_ge (S.min'_le j hj)) hji
  · refine ⟨n, le_rfl, fun j ↦ ⟨fun _ ↦ j.isLt, fun _ ↦ ?_⟩⟩
    by_contra! hn
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩

private noncomputable def pushWeight {n m : ℕ} (f : Fin n → Fin m)
    (w : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), w i

private theorem weightPrefix_push {n m : ℕ} (f : Fin n → Fin m) (w : Fin n → ℝ) (k : ℕ) :
    weightPrefix (pushWeight f w) k =
      ∑ i ∈ Finset.univ.filter (fun i ↦ (f i).val < k), w i := by
  classical
  unfold weightPrefix pushWeight
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

private theorem weightPrefix_push_clipped {n m : ℕ} (f : Fin n →o Fin m)
    (s : ℝ) (w : Fin n → ℝ) (k : ℕ) :
    weightPrefix (pushWeight f (clippedWeight s w)) k =
      min s (weightPrefix (pushWeight f w) k) - min s 0 := by
  obtain ⟨l, hl, he⟩ := exists_cut (fun i ↦ (f i).val < k)
    (fun i j hij hj ↦ lt_of_le_of_lt (f.monotone hij) hj)
  have hsets : Finset.univ.filter (fun i : Fin n ↦ (f i).val < k) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < l) := by
    ext i
    simp [he]
  rw [weightPrefix_push, weightPrefix_push, hsets]
  exact weightPrefix_clipped s w l hl

private theorem pushWeight_clipped {n m : ℕ} (f : Fin n →o Fin m)
    (s : ℝ) (w : Fin n → ℝ) (j : Fin m) :
    pushWeight f (clippedWeight s w) j = clippedWeight s (pushWeight f w) j := by
  have h₁ := weightPrefix_push_clipped f s w (j.val + 1)
  have h₂ := weightPrefix_push_clipped f s w j.val
  rw [weightPrefix_succ] at h₁
  rw [h₂] at h₁
  change _ = min s (weightPrefix (pushWeight f w) (j.val + 1)) - _
  linarith

private noncomputable def signedPrimitive {n : ℕ} (g : Fin n → ℤˣ) (w : Fin n → ℝ)
    (s : ℝ) : ℝ :=
  ∑ i, ((g i : ℤ) : ℝ) * clippedWeight s w i

private theorem signedPrimitive_push {n m : ℕ} (f : Fin n →o Fin m) (g : Fin m → ℤˣ)
    (w : Fin n → ℝ) (s : ℝ) :
    signedPrimitive g (pushWeight f w) s = signedPrimitive (g ∘ f) w s := by
  classical
  unfold signedPrimitive
  simp only [← pushWeight_clipped, pushWeight, Finset.mul_sum, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i ↦ ((g (f i) : ℤ) : ℝ) * clippedWeight s w i)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

private theorem signedPrimitive_flip {n : ℕ} (g : Fin n → ℤˣ) (w : Fin n → ℝ) (s : ℝ) :
    signedPrimitive (fun i ↦ -g i) w s = -signedPrimitive g w s := by
  simp only [signedPrimitive, Units.val_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

private theorem signedPrimitive_continuous {n : ℕ} (g : Fin n → ℤˣ) (s : ℝ) :
    Continuous (fun w : stdSimplex ℝ (Fin n) ↦ signedPrimitive g w s) := by
  unfold signedPrimitive clippedWeight weightPrefix
  fun_prop

private theorem signedPrimitive_ne_zero {n : ℕ} (g : Fin n → ℤˣ)
    (w : stdSimplex ℝ (Fin n)) : signedPrimitive g w ≠ 0 := by
  intro h
  have hw : ∃ i, 0 < w i := by
    by_contra! hh
    have ht := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ hh i)
    rw [stdSimplex.sum_eq_one] at ht
    norm_num at ht
  obtain ⟨i, hi⟩ := hw
  let a := weightPrefix w i.val
  let b := weightPrefix w (i.val + 1)
  have hm := weightPrefix_mono (stdSimplex.zero_le w)
  have hab : a < b := by
    dsimp [a, b]
    rw [weightPrefix_succ]
    linarith
  have ha := congrFun h a
  have hb := congrFun h b
  have hs : signedPrimitive g w b - signedPrimitive g w a =
      ((g i : ℤ) : ℝ) * (b - a) := by
    unfold signedPrimitive
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · change ((g i : ℤ) : ℝ) * (min b b - min b a) -
        ((g i : ℤ) : ℝ) * (min a b - min a a) = _
      simp [min_eq_left hab.le, min_eq_right hab.le]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hji | hij
      · have hh : weightPrefix w (j.val + 1) ≤ a := hm (by exact hji)
        have hh' : weightPrefix w j.val ≤ a := (hm (Nat.le_succ _)).trans hh
        simp [clippedWeight, min_eq_right hh, min_eq_right hh', min_eq_right (hh.trans hab.le),
          min_eq_right (hh'.trans hab.le)]
      · have hh : b ≤ weightPrefix w j.val := hm (by exact hij)
        have hh' : b ≤ weightPrefix w (j.val + 1) := hh.trans (hm (Nat.le_succ _))
        simp [clippedWeight, min_eq_left hh, min_eq_left hh', min_eq_left (hab.le.trans hh),
          min_eq_left (hab.le.trans hh')]
    · simp
  rw [ha, hb, Pi.zero_apply, Pi.zero_apply, sub_self] at hs
  exact (mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (sub_ne_zero.mpr hab.ne')) hs.symm

private abbrev PrimitiveSpace := {p : ℝ → ℝ // p ≠ 0}

private noncomputable def primitiveSimplex {n : ℕ} (g : Fin n → ℤˣ) :
    C(stdSimplex ℝ (Fin n), PrimitiveSpace) :=
  ⟨fun w ↦ ⟨signedPrimitive g w, signedPrimitive_ne_zero g w⟩,
    (continuous_pi fun s ↦ signedPrimitive_continuous g s).subtype_mk _⟩

private noncomputable def primitiveSimplicial : homogeneousBar ℤˣ ⟶
    TopCat.toSSet.obj (TopCat.of PrimitiveSpace) where
  app n := ↾fun g ↦ ((TopCat.of PrimitiveSpace).toSSetObjEquiv n).symm (primitiveSimplex g)
  naturality n m f := by
    ext g
    apply ((TopCat.of PrimitiveSpace).toSSetObjEquiv m).injective
    ext w : 1
    apply Subtype.ext
    funext s
    change signedPrimitive (g ∘ f.unop.toOrderHom) w s =
      signedPrimitive g (stdSimplex.map f.unop w) s
    change Fin (n.unop.len + 1) → ℤˣ at g
    calc
      _ = signedPrimitive g (pushWeight f.unop.toOrderHom w) s :=
        (signedPrimitive_push f.unop.toOrderHom g w s).symm
      _ = _ := by
        congr 2
        funext j
        exact (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).symm

private noncomputable def barPrimitive : EG ℤˣ ⟶ TopCat.of PrimitiveSpace :=
  (sSetTopAdj.homEquiv _ _).symm primitiveSimplicial

private noncomputable def flipPrimitive : TopCat.of PrimitiveSpace ⟶ TopCat.of PrimitiveSpace :=
  TopCat.ofHom ⟨fun p ↦ ⟨-p.val, neg_ne_zero.mpr p.property⟩,
    continuous_subtype_val.neg.subtype_mk _⟩

private theorem barPrimitive_flip_hom :
    SSet.toTop.map (barTranslate (-1 : ℤˣ)) ≫ barPrimitive = barPrimitive ≫ flipPrimitive := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [barPrimitive, Equiv.apply_symm_apply]
  ext n g
  apply ((TopCat.of PrimitiveSpace).toSSetObjEquiv n).injective
  ext w : 1
  apply Subtype.ext
  funext s
  change signedPrimitive (fun i ↦ (-1 : ℤˣ) * g i) w s = -signedPrimitive g w s
  simpa only [neg_one_mul] using signedPrimitive_flip g w s

private theorem barPrimitive_flip (e : EG ℤˣ) :
    (barPrimitive ((-1 : ℤˣ) • e)).val = -(barPrimitive e).val := by
  exact congrArg Subtype.val (ConcreteCategory.congr_hom barPrimitive_flip_hom e)

private instance : ContinuousConstSMul ℤˣ (EG ℤˣ) where
  continuous_const_smul g := (SSet.toTop.map (barTranslate g)).hom.continuous

open scoped Topology in
private theorem bar_covering (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ (EG ℤˣ × X))) := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  let T := EG ℤˣ × X
  let f : T → Quotient (MulAction.orbitRel ℤˣ T) := Quotient.mk _
  have hdetect (p : T) : ∃ i, (barPrimitive p.1).val i ≠ 0 := by
    by_contra! h
    exact (barPrimitive p.1).property (funext h)
  have hd (p : T) : ∃ U ∈ 𝓝 p, ∀ g : ℤˣ, ((g • ·) '' U ∩ U).Nonempty → g • p = p := by
    obtain ⟨i, hi⟩ := hdetect p
    let U : Set T := {q | 0 < (barPrimitive p.1).val i * (barPrimitive q.1).val i}
    have hU : IsOpen U := isOpen_lt continuous_const
      (continuous_const.mul ((continuous_apply i).comp (barPrimitive.hom.continuous.comp
        continuous_fst).subtype_val))
    refine ⟨U, hU.mem_nhds (mul_self_pos.mpr hi), ?_⟩
    intro g hg
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ _
    · obtain ⟨r, ⟨q, hq, rfl⟩, hr⟩ := hg
      change 0 < (barPrimitive p.1).val i * (barPrimitive q.1).val i at hq
      change 0 < (barPrimitive p.1).val i * (barPrimitive ((-1 : ℤˣ) • q.1)).val i at hr
      rw [barPrimitive_flip, Pi.neg_apply, mul_neg] at hr
      linarith
  have hu : f '' {e | MulAction.stabilizer ℤˣ e = ⊥} = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      refine ⟨p, (Subgroup.eq_bot_iff_forall _).mpr (fun g hg ↦ ?_), rfl⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · rfl
      · obtain ⟨i, hi⟩ := hdetect p
        have he := congrArg (fun x : T ↦ (barPrimitive x.1).val i)
          (MulAction.mem_stabilizer_iff.mp hg)
        change (barPrimitive ((-1 : ℤˣ) • p.1)).val i = _ at he
        rw [barPrimitive_flip, Pi.neg_apply] at he
        exact (hi (by linarith)).elim
  rw [← hu]
  exact isQuotientMap_quotient_mk'.isCoveringMapOn_of_smul_disjoint Quotient.eq'' hd

open CategoryTheory Opposite AlgebraicTopology Limits Simplicial OMA.S_mo_285804
open scoped BigOperators

universe u

private abbrev coeff := ModuleCat.of ℚ (ULift.{u} ℚ)
private noncomputable abbrev singular := (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj coeff
private abbrev SS (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X).obj (op ⦋n⦌)

private noncomputable def basisι (X : TopCat.{u}) (n : ℕ) (s : SS X n) :
    coeff ⟶ (singular.obj X).X n :=
  Sigma.ι (fun _ : SS X n ↦ coeff) s

private theorem chain_hom_ext {X : TopCat.{u}} {n : ℕ} {Y : ModuleCat.{u} ℚ}
    {f g : (singular.obj X).X n ⟶ Y} (h : ∀ s, basisι X n s ≫ f = basisι X n s ≫ g) :
    f = g := by
  apply Sigma.hom_ext
  exact h

private theorem basisι_map {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (s : SS X n) :
    basisι X n s ≫ (singular.map f).f n = basisι Y n ((TopCat.toSSet.map f).app _ s) := by
  apply Sigma.ι_desc

private theorem basisι_d (X : TopCat.{u}) (n : ℕ) (s : SS X (n + 1)) :
    basisι X (n + 1) s ≫ (singular.obj X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • basisι X n ((TopCat.toSSet.obj X).δ i s) := by
  change _ ≫ ((alternatingFaceMapComplex _).obj _).d (n + 1) n = _
  rw [alternatingFaceMapComplex_obj_d]
  unfold AlternatingFaceMapComplex.objD
  erw [Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  change Sigma.ι (fun _ : SS X (n + 1) ↦ coeff) s ≫
      ((-1 : ℤ) ^ i.val • Sigma.desc (fun t : SS X (n + 1) ↦
        basisι X n ((TopCat.toSSet.obj X).δ i t))) = _
  rw [Preadditive.comp_zsmul, Sigma.ι_desc]

private noncomputable def chainDegreesEquiv (X : TopCat.{u}) (n : ℕ) :
    (singular.obj X).X n ≃ₗ[ℚ] (SS X n →₀ ULift.{u} ℚ) :=
  by
    classical
    exact (ModuleCat.coprodIsoDirectSum (fun _ : SS X n ↦ coeff)).toLinearEquiv.trans
      (finsuppLEquivDirectSum ℚ (ULift.{u} ℚ) (SS X n)).symm

private theorem chainDegreesEquiv_basis (X : TopCat.{u}) (n : ℕ) (s : SS X n)
    (q : ULift.{u} ℚ) :
    chainDegreesEquiv X n (basisι X n s q) = Finsupp.single s q := by
  classical
  change (finsuppLEquivDirectSum ℚ (ULift.{u} ℚ) (SS X n)).symm
    ((basisι X n s ≫ (ModuleCat.coprodIsoDirectSum (fun _ : SS X n ↦ coeff)).hom) q) = _
  let Z := fun _ : SS X n ↦ coeff
  change (finsuppLEquivDirectSum ℚ (ULift.{u} ℚ) (SS X n)).symm
    ((Sigma.ι Z s ≫ (ModuleCat.coprodIsoDirectSum Z).hom) q) = _
  rw [ModuleCat.ι_coprodIsoDirectSum_hom]
  exact finsuppLEquivDirectSum_symm_lof _ _ _ _ _

private abbrev simplexDomain (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private noncomputable abbrev simplexChart (X : TopCat.{u}) (n : ℕ) :
    SS X n ≃ C(simplexDomain n, X) :=
  X.toSSetObjEquiv _

private theorem simplexChart_map {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (s : SS X n) :
    simplexChart Y n ((TopCat.toSSet.map f).app _ s) =
      f.hom.comp (simplexChart X n s) := rfl

private theorem simplexChart_face (X : TopCat.{u}) {n : ℕ} (s : SS X (n + 1))
    (i : Fin (n + 2)) (x : simplexDomain n) :
    simplexChart X n ((TopCat.toSSet.obj X).δ i s) x =
      simplexChart X (n + 1) s (stdSimplex.map i.succAbove x) := rfl

open scoped unitInterval

private noncomputable def simplexContraction (n : ℕ) (v : simplexDomain n) :
    C(I × simplexDomain n, simplexDomain n) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • v.val + (tx.1 : ℝ) • tx.2.val,
    convex_stdSimplex ℝ _ v.property tx.2.property (sub_nonneg.mpr tx.1.2.2) tx.1.2.1
      (sub_add_cancel 1 _)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

private theorem simplexContraction_zero (n : ℕ) (v x : simplexDomain n) :
    simplexContraction n v (0, x) = v := by
  apply Subtype.ext
  simp [simplexContraction]

private theorem simplexContraction_one (n : ℕ) (v x : simplexDomain n) :
    simplexContraction n v (1, x) = x := by
  apply Subtype.ext
  simp [simplexContraction]

private theorem exists_simplex_lift {X Y : TopCat.{u}} (f : X ⟶ Y)
    (cov : IsCoveringMap f) (surj : Function.Surjective f) (n : ℕ) (s : SS Y n) :
    ∃ t : SS X n, (TopCat.toSSet.map f).app _ t = s := by
  let v : simplexDomain n := stdSimplex.vertex 0
  obtain ⟨x, hx⟩ := surj (simplexChart Y n s v)
  let H := (simplexChart Y n s).comp (simplexContraction n v)
  have h (a : simplexDomain n) : H (0, a) = f ((ContinuousMap.const _ x) a) := by
    simpa [H, simplexContraction_zero] using hx.symm
  let L := cov.liftHomotopy H (ContinuousMap.const _ x) h
  let M : C(simplexDomain n, X) := L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  refine ⟨(simplexChart X n).symm M, (simplexChart Y n).injective ?_⟩
  rw [simplexChart_map, Equiv.apply_symm_apply]
  ext a
  change (f ∘ L) (1, a) = _
  rw [IsCoveringMap.liftHomotopy_lifts]
  change simplexChart Y n s (simplexContraction n v (1, a)) = _
  rw [simplexContraction_one]

private theorem simplex_eq_of_lifts {X Y : TopCat.{u}} (f : X ⟶ Y)
    (cov : IsCoveringMap f) {n : ℕ} (a b : SS X n)
    (h : (TopCat.toSSet.map f).app _ a = (TopCat.toSSet.map f).app _ b)
    (v : simplexDomain n) (h₀ : simplexChart X n a v = simplexChart X n b v) : a = b := by
  apply (simplexChart X n).injective
  apply DFunLike.coe_injective
  refine cov.eq_of_comp_eq (simplexChart X n a).continuous (simplexChart X n b).continuous ?_ v h₀
  exact congrArg (fun s ↦ ⇑(simplexChart Y n s)) h

private abbrev signQuotient (T : Type u) [TopologicalSpace T] [MulAction ℤˣ T] :=
  TopCat.of (Quotient (MulAction.orbitRel ℤˣ T))

private def signQuotientMap (T : Type u) [TopologicalSpace T] [MulAction ℤˣ T] :
    TopCat.of T ⟶ signQuotient T :=
  TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩

private def signFlip (T : Type u) [TopologicalSpace T] [MulAction ℤˣ T]
    [ContinuousConstSMul ℤˣ T] : TopCat.of T ⟶ TopCat.of T :=
  TopCat.ofHom ⟨fun t ↦ (-1 : ℤˣ) • t, continuous_const_smul _⟩

private theorem signFlip_proj (T : Type u) [TopologicalSpace T] [MulAction ℤˣ T]
    [ContinuousConstSMul ℤˣ T] :
    signFlip T ≫ signQuotientMap T = signQuotientMap T := by
  ext t
  apply Quotient.sound
  exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨-1, rfl⟩)

private theorem signFlip_flip (T : Type u) [TopologicalSpace T] [MulAction ℤˣ T]
    [ContinuousConstSMul ℤˣ T] :
    signFlip T ≫ signFlip T = 𝟙 (TopCat.of T) := by
  ext t
  change (-1 : ℤˣ) • (-1 : ℤˣ) • t = t
  simp [smul_smul]

variable {T : Type u} [TopologicalSpace T] [MulAction ℤˣ T] [ContinuousConstSMul ℤˣ T]

private noncomputable def signLift (cov : IsCoveringMap (signQuotientMap T))
    (n : ℕ) (s : SS (signQuotient T) n) : SS (TopCat.of T) n :=
  (exists_simplex_lift (signQuotientMap T) cov Quotient.mk_surjective n s).choose

private theorem signLift_proj (cov : IsCoveringMap (signQuotientMap T))
    (n : ℕ) (s : SS (signQuotient T) n) :
    (TopCat.toSSet.map (signQuotientMap T)).app _ (signLift cov n s) = s :=
  (exists_simplex_lift (signQuotientMap T) cov Quotient.mk_surjective n s).choose_spec

private noncomputable abbrev flipSimplex {n : ℕ} (s : SS (TopCat.of T) n) :
    SS (TopCat.of T) n :=
  (TopCat.toSSet.map (signFlip T)).app _ s

private theorem flipSimplex_proj {n : ℕ} (s : SS (TopCat.of T) n) :
    (TopCat.toSSet.map (signQuotientMap T)).app _ (flipSimplex s) =
      (TopCat.toSSet.map (signQuotientMap T)).app _ s := by
  change ((TopCat.toSSet.map (signFlip T) ≫ TopCat.toSSet.map (signQuotientMap T)).app _) s = _
  rw [← Functor.map_comp, signFlip_proj]

private theorem flipSimplex_flip {n : ℕ} (s : SS (TopCat.of T) n) :
    flipSimplex (flipSimplex s) = s := by
  change ((TopCat.toSSet.map (signFlip T) ≫ TopCat.toSSet.map (signFlip T)).app _) s = _
  rw [← Functor.map_comp, signFlip_flip]
  exact congrArg (fun k : TopCat.toSSet.obj (TopCat.of T) ⟶
    TopCat.toSSet.obj (TopCat.of T) ↦ k.app (op ⦋n⦌) s)
    (TopCat.toSSet.map_id (TopCat.of T))

private theorem signLifts_eq_or_flip (cov : IsCoveringMap (signQuotientMap T))
    {n : ℕ} (a b : SS (TopCat.of T) n)
    (h : (TopCat.toSSet.map (signQuotientMap T)).app _ a =
      (TopCat.toSSet.map (signQuotientMap T)).app _ b) :
    a = b ∨ a = flipSimplex b := by
  let v : simplexDomain n := stdSimplex.vertex 0
  have he : signQuotientMap T (simplexChart _ n a v) =
      signQuotientMap T (simplexChart _ n b v) :=
    congrArg (fun s ↦ simplexChart _ n s v) h
  have ho := (MulAction.orbitRel_apply (G := ℤˣ)).mp
    (Quotient.exact (s := MulAction.orbitRel ℤˣ T) he)
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp ho
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact Or.inl (simplex_eq_of_lifts _ cov a b h v (by simpa only [one_smul] using hg.symm))
  · exact Or.inr (simplex_eq_of_lifts _ cov a (flipSimplex b)
      (h.trans (flipSimplex_proj b).symm) v hg.symm)

private noncomputable def averagedLifts {n : ℕ} (s : SS (TopCat.of T) n) :
    coeff ⟶ (singular.obj (TopCat.of T)).X n :=
  (1 / 2 : ℚ) • (basisι _ _ s + basisι _ _ (flipSimplex s))

private theorem averagedLifts_eq (cov : IsCoveringMap (signQuotientMap T))
    {n : ℕ} (a b : SS (TopCat.of T) n)
    (h : (TopCat.toSSet.map (signQuotientMap T)).app _ a =
      (TopCat.toSSet.map (signQuotientMap T)).app _ b) :
    averagedLifts a = averagedLifts b := by
  rcases signLifts_eq_or_flip cov a b h with rfl | rfl
  · rfl
  · simp [averagedLifts, flipSimplex_flip, add_comm]

private noncomputable def signTransferDegree (cov : IsCoveringMap (signQuotientMap T)) (n : ℕ) :
    (singular.obj (signQuotient T)).X n ⟶ (singular.obj (TopCat.of T)).X n :=
  Sigma.desc (fun s ↦ averagedLifts (signLift cov n s))

private theorem signTransferDegree_basis (cov : IsCoveringMap (signQuotientMap T))
    (n : ℕ) (s : SS (signQuotient T) n) :
    basisι _ _ s ≫ signTransferDegree cov n = averagedLifts (signLift cov n s) :=
  Sigma.ι_desc _ _

private theorem ss_map_δ {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : SS X (n + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.map f).app _ ((TopCat.toSSet.obj X).δ i s) =
      (TopCat.toSSet.obj Y).δ i ((TopCat.toSSet.map f).app _ s) :=
  ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality (SimplexCategory.δ i).op).symm s

private theorem averagedLifts_d {n : ℕ} (s : SS (TopCat.of T) (n + 1)) :
    averagedLifts s ≫ (singular.obj (TopCat.of T)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        averagedLifts ((TopCat.toSSet.obj (TopCat.of T)).δ i s) := by
  simp only [averagedLifts, Linear.smul_comp, Preadditive.add_comp, basisι_d, ss_map_δ,
    ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

private noncomputable def signTransfer (cov : IsCoveringMap (signQuotientMap T)) :
    singular.obj (signQuotient T) ⟶ singular.obj (TopCat.of T) :=
  ChainComplex.ofHom (signTransferDegree cov) (fun n ↦ by
    apply chain_hom_ext
    intro s
    simp only [← Category.assoc, signTransferDegree_basis, averagedLifts_d, basisι_d,
      Preadditive.sum_comp, Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply averagedLifts_eq cov
    rw [ss_map_δ, signLift_proj, signLift_proj])

private theorem signTransfer_section (cov : IsCoveringMap (signQuotientMap T)) :
    signTransfer cov ≫ singular.map (signQuotientMap T) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply chain_hom_ext
  intro s
  change basisι _ _ s ≫ (signTransferDegree cov n ≫ _) = _
  rw [← Category.assoc, signTransferDegree_basis]
  simp only [averagedLifts, Linear.smul_comp, Preadditive.add_comp, basisι_map, flipSimplex_proj,
    signLift_proj, HomologicalComplex.id_f, Category.comp_id, ← two_smul ℚ, smul_smul]
  norm_num

private noncomputable abbrev chainDual :=
  HomologicalComplex.opFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) ⋙
    (preadditiveYoneda.obj coeff).mapHomologicalComplex (ComplexShape.up ℕ)

private noncomputable abbrev cochain := singular.op ⋙ chainDual

private theorem nonzero_cohomology_of_cycle (X : TopCat.{u}) (n : ℕ)
    (z : (singular.obj X).X (n + 1))
    (hz : (singular.obj X).d (n + 1) n z = 0)
    (hn : ∀ y : (singular.obj X).X (n + 2), (singular.obj X).d (n + 2) (n + 1) y ≠ z) :
    ¬ IsZero ((rationalCohomology (n + 1)).obj (op X)) := by
  let B := LinearMap.range ((singular.obj X).d (n + 2) (n + 1)).hom
  have hq : B.mkQ z ≠ 0 := by
    intro he
    have hm : z ∈ LinearMap.ker B.mkQ := he
    rw [Submodule.ker_mkQ] at hm
    obtain ⟨y, hy⟩ := hm
    exact hn y hy
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hq
  let φ : (singular.obj X).X (n + 1) ⟶ coeff :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp (f.comp B.mkQ))
  have hφ : (singular.obj X).d (n + 2) (n + 1) ≫ φ = 0 := by
    ext y
    have hb : (singular.obj X).d (n + 2) (n + 1) y ∈ B := ⟨y, rfl⟩
    rw [← Submodule.ker_mkQ B] at hb
    change f (B.mkQ ((singular.obj X).d (n + 2) (n + 1) y)) = 0
    have hv : B.mkQ ((singular.obj X).d (n + 2) (n + 1) y) = 0 := hb
    rw [hv, map_zero]
  intro hzero
  let S := (cochain.obj (op X)).sc' n (n + 1) (n + 2)
  have hs : S.Exact := by
    apply S.exact_iff_isZero_homology.mpr
    exact (Iso.isZero_iff ((cochain.obj (op X)).homologyIsoSc' n (n + 1) (n + 2)
      (by simp) (by simp))).mp hzero
  obtain ⟨g, hg⟩ := S.ab_exact_iff.mp hs φ hφ
  change ((singular.obj X).X n ⟶ coeff) at g
  have he : (singular.obj X).d (n + 1) n ≫ g = φ := hg
  have h := congrArg (fun k : (singular.obj X).X (n + 1) ⟶ coeff ↦ (k z).down) he
  change (g ((singular.obj X).d (n + 1) n z)).down = f (B.mkQ z) at h
  rw [hz, map_zero, hf] at h
  exact zero_ne_one h

set_option maxHeartbeats 1000000 in
private theorem rationalCohomology_homotopy (n : ℕ) {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : f.hom.Homotopy g.hom) :
    (rationalCohomology n).map f.op = (rationalCohomology n).map g.op := by
  have H' : TopCat.Homotopy f g := H
  let K := (H'.singularChainComplexFunctorObjMap coeff).op
  change HomologicalComplex.homologyMap (cochain.map f.op) n =
    HomologicalComplex.homologyMap (cochain.map g.op) n
  exact ((preadditiveYoneda.obj coeff).mapHomotopy K).homologyMap_eq n

private theorem point_cohomology_two :
    IsZero ((rationalCohomology 2).obj (op (TopCat.of PUnit.{u + 1}))) := by
  let P := TopCat.of PUnit.{u + 1}
  let e := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{u} ℚ) coeff P
  let A := (ChainComplex.alternatingConst (C := ModuleCat.{u} ℚ)).obj
    (∐ fun _ : P ↦ coeff)
  have he : chainDual.obj (op (singular.obj P)) ≅ chainDual.obj (op A) :=
    chainDual.mapIso e.op.symm
  apply (Iso.isZero_iff ((HomologicalComplex.homologyFunctor _ _ 2).mapIso he)).2
  let S := (chainDual.obj (op A)).sc' 1 2 3
  apply (Iso.isZero_iff ((chainDual.obj (op A)).homologyIsoSc' 1 2 3
    (by simp) (by simp))).mpr
  apply S.exact_iff_isZero_homology.mp
  apply S.ab_exact_iff.mpr
  intro ψ _
  have h : A.d 2 1 = 𝟙 _ := by
    simp [A, ChainComplex.alternatingConst, HomologicalComplex.alternatingConst, ComplexShape.down]
  let ψ' : A.X 1 ⟶ coeff := ψ
  refine ⟨ψ, ?_⟩
  change A.d 2 1 ≫ ψ' = ψ
  rw [h]
  exact Category.id_comp ψ'

private theorem contractible_source_cohomology_two {X Y : TopCat.{u}} [ContractibleSpace X]
    (f : X ⟶ Y) : (rationalCohomology 2).map f.op = 0 := by
  obtain ⟨x, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let P := TopCat.of PUnit.{u + 1}
  let a : X ⟶ P := TopCat.const PUnit.unit
  let b : P ⟶ Y := TopCat.const (f x)
  have hh : f.hom.Homotopy (a ≫ b).hom := (ContinuousMap.Homotopy.refl f.hom).comp H
  rw [rationalCohomology_homotopy 2 hh, op_comp, Functor.map_comp]
  rw [point_cohomology_two.eq_of_tgt ((rationalCohomology 2).map b.op) 0, zero_comp]


private theorem borel_pullback_zero (X : Type) [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [ContractibleSpace X] :
    (rationalCohomology 2).map (borelProjection ℤˣ X).op = 0 := by
  let T := EG ℤˣ × X
  let p := signQuotientMap T
  let q := borelProjection ℤˣ X
  let s : TopCat.of T ⟶ TopCat.of X := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  have hcomp : p ≫ q = s ≫ signQuotientMap X := rfl
  have hz : (rationalCohomology 2).map q.op ≫ (rationalCohomology 2).map p.op = 0 := by
    rw [← Functor.map_comp, ← op_comp, hcomp, op_comp, Functor.map_comp,
      contractible_source_cohomology_two (signQuotientMap X), zero_comp]
  have cov : IsCoveringMap p := bar_covering X
  let R := chainDual ⋙ HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) 2
  have hsec := congrArg (fun f ↦ R.map f.op) (signTransfer_section cov)
  simp only [CategoryTheory.op_comp, CategoryTheory.op_id, R.map_comp, R.map_id] at hsec
  change (rationalCohomology 2).map p.op ≫ R.map (signTransfer cov).op = 𝟙 _ at hsec
  let A : AddCommGrpCat := (rationalCohomology 2).obj (op (OrbitSpace ℤˣ X))
  let B : AddCommGrpCat := (rationalCohomology 2).obj (op (Borel ℤˣ X))
  let C : AddCommGrpCat := (rationalCohomology 2).obj (op (TopCat.of T))
  let a : A ⟶ B := (rationalCohomology 2).map q.op
  let b : B ⟶ C := (rationalCohomology 2).map p.op
  let c : C ⟶ B := R.map (signTransfer cov).op
  change a = 0
  ext x
  change a x = 0
  have h₁ : c (b (a x)) = a x :=
    congrArg (fun f : B ⟶ B ↦ f (a x)) hsec
  have h₂ : b (a x) = 0 := congrArg (fun f : A ⟶ C ↦ f x) hz
  rw [h₂, map_zero] at h₁
  exact h₁.symm


private abbrev Grid (n m : ℕ) := Fin (n + 1) → Fin (m + 1) → ℕ

private def Grid.face {n m : ℕ} (i : Fin (n + 2)) (c : Grid (n + 1) m) : Grid n m :=
  fun j k ↦ c (i.succAbove j) k

private def Grid.embedFace {n m : ℕ} (i : Fin (m + 2)) (c : Grid n m) : Grid n (m + 1) :=
  fun j k ↦ ∑ l : Fin (m + 1), if i.succAbove l = k then c j l else 0

private def zeroGrid : List (Bool × Grid 0 0) :=
  [(false, ![![2]])]

private def oneGrid : List (Bool × Grid 1 1) :=
  [(false, ![![2, 0], ![1, 1]]),
   (false, ![![1, 1], ![0, 2]])]

private def twoGrid : List (Bool × Grid 2 2) :=
  [(false, ![![2, 0, 0], ![1, 1, 0], ![1, 0, 1]]),
   (false, ![![1, 1, 0], ![0, 2, 0], ![0, 1, 1]]),
   (true, ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]),
   (false, ![![1, 0, 1], ![0, 1, 1], ![0, 0, 2]])]

private def threeGrid : List (Bool × Grid 3 3) :=
  [(false, ![![2, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]),
   (false, ![![1, 1, 0, 0], ![0, 2, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]]),
   (true, ![![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]]),
   (false, ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 1]]),
   (false, ![![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 0, 2, 0], ![0, 0, 1, 1]]),
   (true, ![![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]]),
   (false, ![![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]),
   (false, ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 2]])]

private def gridBoundary {n m : ℕ} (l : List (Bool × Grid (n + 1) m)) :
    List (Bool × Grid n m) :=
  l.flatMap fun (sgn, c) ↦ List.ofFn fun i : Fin (n + 2) ↦
    (xor sgn (i.val % 2 == 1), Grid.face i c)

private def gridEmbeddings {n m : ℕ} (l : List (Bool × Grid n m)) :
    List (Bool × Grid n (m + 1)) :=
  l.flatMap fun (sgn, c) ↦ List.ofFn fun i : Fin (m + 2) ↦
    (xor sgn (i.val % 2 == 1), Grid.embedFace i c)

private def positiveGrids {n m : ℕ} (l : List (Bool × Grid n m)) : List (Grid n m) :=
  (l.filter fun x ↦ !x.1).map Prod.snd

private def negativeGrids {n m : ℕ} (l : List (Bool × Grid n m)) : List (Grid n m) :=
  (l.filter Prod.fst).map Prod.snd

private def gridBalanced {n m : ℕ} (l r : List (Bool × Grid n m)) : Prop :=
  (positiveGrids l ++ negativeGrids r).Perm (negativeGrids l ++ positiveGrids r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem gridBoundary_one :
    gridBalanced (gridBoundary oneGrid) (gridEmbeddings zeroGrid) := by
  unfold gridBalanced
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem gridBoundary_two :
    gridBalanced (gridBoundary twoGrid) (gridEmbeddings oneGrid) := by
  unfold gridBalanced
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem gridBoundary_three :
    gridBalanced (gridBoundary threeGrid) (gridEmbeddings twoGrid) := by
  unfold gridBalanced
  decide +kernel

private def Grid.valid {n m : ℕ} (c : Grid n m) : Prop :=
  ∀ j, ∑ k, c j k = 2

private instance {n m : ℕ} (c : Grid n m) : Decidable (Grid.valid c) := by
  unfold Grid.valid
  infer_instance

private theorem Grid.valid_face {n m : ℕ} {c : Grid (n + 1) m} (h : Grid.valid c)
    (i : Fin (n + 2)) : Grid.valid (Grid.face i c) := fun j ↦ h (i.succAbove j)

private theorem Grid.valid_embedFace {n m : ℕ} {c : Grid n m} (h : Grid.valid c)
    (i : Fin (m + 2)) : Grid.valid (Grid.embedFace i c) := by
  intro j
  simp only [Grid.embedFace]
  rw [Finset.sum_comm]
  simpa using h j

private abbrev DyadicSimplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private noncomputable def gridInterpolate {n m : ℕ} (c : Grid n m) :
    C(DyadicSimplex n, DyadicSimplex m) :=
  if hc : Grid.valid c then
    ⟨fun x ↦ ⟨fun k ↦ (∑ j, x j * (c j k : ℝ)) / 2, by
      constructor
      · intro k
        exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (stdSimplex.zero_le x j)
          (Nat.cast_nonneg _)) (by norm_num)
      · simp only [← Finset.sum_div]
        rw [Finset.sum_comm]
        have hrow (j) : ∑ k, (c j k : ℝ) = 2 := by exact_mod_cast hc j
        simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul, stdSimplex.sum_eq_one]
        norm_num⟩,
      Continuous.subtype_mk (continuous_pi fun k ↦
        (continuous_finset_sum _ fun j _ ↦
          (((continuous_apply j).comp continuous_subtype_val).mul continuous_const)).div_const 2) _⟩
  else ContinuousMap.const _ (stdSimplex.vertex 0)

private theorem gridInterpolate_apply {n m : ℕ} (c : Grid n m) (hc : Grid.valid c)
    (x : DyadicSimplex n) (k : Fin (m + 1)) :
    gridInterpolate c x k = (∑ j, x j * (c j k : ℝ)) / 2 := by
  simp only [gridInterpolate, dif_pos hc]
  rfl

private theorem gridInterpolate_face {n m : ℕ} (c : Grid (n + 1) m) (hc : Grid.valid c)
    (i : Fin (n + 2)) (x : DyadicSimplex n) :
    gridInterpolate c (stdSimplex.map i.succAbove x) = gridInterpolate (Grid.face i c) x := by
  apply stdSimplex.ext
  funext k
  rw [gridInterpolate_apply c hc, gridInterpolate_apply _ (Grid.valid_face hc i)]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Finset.sum_mul, Grid.face, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem gridInterpolate_embedFace {n m : ℕ} (c : Grid n m) (hc : Grid.valid c)
    (i : Fin (m + 2)) (x : DyadicSimplex n) :
    stdSimplex.map i.succAbove (gridInterpolate c x) = gridInterpolate (Grid.embedFace i c) x := by
  apply stdSimplex.ext
  funext k
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [gridInterpolate_apply _ (Grid.valid_embedFace hc i)]
  simp only [Finset.sum_filter, gridInterpolate_apply c hc, ← Finset.sum_div,
    Grid.embedFace, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs with h
  · rfl
  · simp

private def gridTable (n : ℕ) : List (Bool × Grid n n) :=
  match n with
  | 0 => zeroGrid
  | 1 => oneGrid
  | 2 => twoGrid
  | 3 => threeGrid
  | _ => []

private theorem gridTable_valid (n : ℕ) : ∀ c ∈ gridTable n, Grid.valid c.2 := by
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · simp [gridTable]

private theorem gridTable_balanced (n : ℕ) (hn : n < 3) :
    gridBalanced (gridBoundary (gridTable (n + 1))) (gridEmbeddings (gridTable n)) := by
  rcases n with _ | _ | _ | n
  · exact gridBoundary_one
  · exact gridBoundary_two
  · exact gridBoundary_three
  · omega

private theorem gridBalanced_sum {n m : ℕ} {l r : List (Bool × Grid n m)}
    (h : gridBalanced l r) {A : Type*} [AddCommGroup A] (f : Grid n m → A) :
    (l.map fun (b, c) ↦ if b then -f c else f c).sum =
      (r.map fun (b, c) ↦ if b then -f c else f c).sum := by
  have aux (t : List (Bool × Grid n m)) :
      (t.map fun (b, c) ↦ if b then -f c else f c).sum =
        ((positiveGrids t).map f).sum - ((negativeGrids t).map f).sum := by
    induction t with
    | nil => simp [positiveGrids, negativeGrids]
    | cons e t ih =>
      obtain ⟨b, c⟩ := e
      cases b <;> simp [positiveGrids, negativeGrids] at ih ⊢ <;> rw [ih] <;> abel
  rw [aux, aux]
  have he := (h.map f).sum_eq
  simp only [List.map_append, List.sum_append] at he
  rw [sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using he

private def gridCumulative {n m : ℕ} (c : Grid n m) (j : Fin (n + 1))
    (k : Fin (m + 1)) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ l ≤ k), c j l

private def Grid.halfStep {n : ℕ} (c : Grid n n) : Prop :=
  ∀ k : Fin n, ∃ l : Fin n, ∃ b : Fin 2, ∀ j : Fin (n + 1),
    gridCumulative c j k.castSucc = b.val + if j ≤ l.castSucc then 1 else 0

private instance {n : ℕ} (c : Grid n n) : Decidable (Grid.halfStep c) := by
  unfold Grid.halfStep
  infer_instance

private theorem gridTable_halfStep (n : ℕ) : ∀ c ∈ gridTable n, Grid.halfStep c.2 := by
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · simp [gridTable]

private noncomputable def cumulative {n : ℕ} (x : DyadicSimplex n) (k : Fin (n + 1)) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (n + 1) ↦ l ≤ k), x l

private theorem cumulative_gridInterpolate {n : ℕ} (c : Grid n n)
    (hc : Grid.valid c) (hs : Grid.halfStep c) (k : Fin n) :
    ∃ l : Fin n, ∃ b : Fin 2, ∀ x : DyadicSimplex n,
      cumulative (gridInterpolate c x) k.castSucc =
        ((b.val : ℝ) + cumulative x l.castSucc) / 2 := by
  obtain ⟨l, b, h⟩ := hs k
  refine ⟨l, b, fun x ↦ ?_⟩
  simp only [cumulative, gridInterpolate_apply c hc, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Nat.cast_sum]
  change ∑ j, x j * (gridCumulative c j k.castSucc : ℝ) = _
  simp only [h, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]


private abbrev WildEarring := Earring (ℕ ⊕ ℕ)
private abbrev CounterOrbit := OrbitSpace ℤˣ CounterexampleSpace
private abbrev MiddleOrbit := OrbitSpace ℤˣ (FreeSpace × WildEarring)

private def rawOrbit (p : I × FreeSpace × WildEarring) : CounterOrbit :=
  Quotient.mk'' (joinPoint p.1 p.2.1 p.2.2)

private theorem rawOrbit_quotient : IsQuotientMap rawOrbit :=
  isQuotientMap_quotient_mk'.comp isQuotientMap_quotient_mk'

private def joinHeight (x : CounterexampleSpace) : I :=
  x.lift Prod.fst fun p q (h : (JoinRel FreeSpace WildEarring).r p q) ↦ h.1

private def orbitHeight (x : CounterOrbit) : ℝ :=
  x.lift (fun p ↦ (joinHeight p : ℝ)) (by
    intro a b h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    induction b using Quotient.inductionOn with
    | h p => rfl)

private theorem orbitHeight_continuous : Continuous orbitHeight := by
  apply rawOrbit_quotient.continuous_iff.mpr
  exact continuous_fst.subtype_val

private def lowerOpen : Set CounterOrbit := {x | orbitHeight x < 2 / 3}
private def upperOpen : Set CounterOrbit := {x | 1 / 3 < orbitHeight x}
private abbrev Middle := (lowerOpen ∩ upperOpen : Set CounterOrbit)

private theorem lowerOpen_open : IsOpen lowerOpen :=
  isOpen_lt orbitHeight_continuous continuous_const

private theorem upperOpen_open : IsOpen upperOpen :=
  isOpen_lt continuous_const orbitHeight_continuous

private theorem lower_upper_cover : lowerOpen ∪ upperOpen = Set.univ := by
  ext x
  change (orbitHeight x < 2 / 3 ∨ 1 / 3 < orbitHeight x) ↔ True
  constructor
  · simp
  · intro _
    by_cases h : orbitHeight x < 2 / 3
    · exact Or.inl h
    · exact Or.inr (by linarith)

private def rawMiddle :
    (rawOrbit ⁻¹' (lowerOpen ∩ upperOpen)) → Middle :=
  Set.restrictPreimage (lowerOpen ∩ upperOpen) rawOrbit

private theorem rawMiddle_quotient : IsQuotientMap rawMiddle :=
  rawOrbit_quotient.restrictPreimage_isOpen (lowerOpen_open.inter upperOpen_open)

private def rawExtract (p : rawOrbit ⁻¹' (lowerOpen ∩ upperOpen)) : MiddleOrbit :=
  Quotient.mk'' p.val.2

private theorem rawExtract_fiber (p q : rawOrbit ⁻¹' (lowerOpen ∩ upperOpen))
    (h : rawMiddle p = rawMiddle q) : rawExtract p = rawExtract q := by
  have hh : rawOrbit p.val = rawOrbit q.val := congrArg Subtype.val h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' hh))
  have he : (JoinRel FreeSpace WildEarring).r
      (q.val.1, g • q.val.2.1, g • q.val.2.2) p.val := Quotient.exact hg
  have hp : 1 / 3 < (p.val.1 : ℝ) := p.property.2
  have hl : (p.val.1 : ℝ) < 2 / 3 := p.property.1
  have h₀ : q.val.1 ≠ 0 := by
    intro hh
    rw [← he.1, hh] at hp
    norm_num at hp
  have h₁ : q.val.1 ≠ 1 := by
    intro hh
    rw [← he.1, hh] at hl
    norm_num at hl
  exact Quotient.sound' (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨g, Prod.ext (he.2.1 h₀) (he.2.2 h₁)⟩))

private noncomputable def overlapExtract : C(Middle, MiddleOrbit) where
  toFun x := rawExtract (rawMiddle_quotient.surjective.hasRightInverse.choose x)
  continuous_toFun := by
    apply rawMiddle_quotient.continuous_iff.mpr
    convert continuous_quotient_mk'.comp continuous_subtype_val.snd using 1
    funext p
    apply rawExtract_fiber
    exact rawMiddle_quotient.surjective.hasRightInverse.choose_spec (rawMiddle p)

private theorem overlapExtract_raw (p : rawOrbit ⁻¹' (lowerOpen ∩ upperOpen)) :
    overlapExtract (rawMiddle p) = rawExtract p :=
  rawExtract_fiber _ _ (rawMiddle_quotient.surjective.hasRightInverse.choose_spec (rawMiddle p))


private noncomputable def gridPrecomp {X : TopCat.{u}} {n m : ℕ}
    (s : SS X m) (c : Grid n m) : SS X n :=
  (simplexChart X n).symm ((simplexChart X m s).comp (gridInterpolate c))

private theorem gridPrecomp_face {X : TopCat.{u}} {n m : ℕ} (s : SS X m)
    {c : Grid (n + 1) m} (hc : Grid.valid c) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (gridPrecomp s c) = gridPrecomp s (Grid.face i c) := by
  apply (simplexChart X n).injective
  ext x
  rw [simplexChart_face]
  simp only [gridPrecomp, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rw [gridInterpolate_face c hc]

private theorem gridPrecomp_embed {X : TopCat.{u}} {n m : ℕ} (s : SS X (m + 1))
    {c : Grid n m} (hc : Grid.valid c) (i : Fin (m + 2)) :
    gridPrecomp ((TopCat.toSSet.obj X).δ i s) c = gridPrecomp s (Grid.embedFace i c) := by
  apply (simplexChart X n).injective
  ext x
  simp only [gridPrecomp, Equiv.apply_symm_apply, ContinuousMap.comp_apply, simplexChart_face]
  rw [gridInterpolate_embedFace c hc]

private def withSign {A : Type*} [Neg A] (b : Bool) (a : A) : A :=
  if b then -a else a

private theorem withSign_comp {P Q R : ModuleCat.{u} ℚ} (b : Bool)
    (f : P ⟶ Q) (g : Q ⟶ R) :
    withSign b f ≫ g = withSign b (f ≫ g) := by
  cases b <;> simp [withSign]

private theorem comp_withSign {P Q R : ModuleCat.{u} ℚ} (b : Bool)
    (f : P ⟶ Q) (g : Q ⟶ R) :
    f ≫ withSign b g = withSign b (f ≫ g) := by
  cases b <;> simp [withSign]

private theorem withSign_pow {A : Type*} [AddCommGroup A] (b : Bool) (i : ℕ) (a : A) :
    withSign b ((-1 : ℤ) ^ i • a) = withSign (xor b (i % 2 == 1)) a := by
  rw [neg_one_pow_eq_pow_mod_two]
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h <;> cases b <;> simp [withSign, h]

private theorem withSign_zsmul {A : Type*} [AddCommGroup A] (b : Bool) (i : ℕ) (a : A) :
    (-1 : ℤ) ^ i • withSign b a = withSign (xor b (i % 2 == 1)) a := by
  rw [neg_one_pow_eq_pow_mod_two]
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h <;> cases b <;> simp [withSign, h]

private theorem withSign_sum {A : Type*} [AddCommGroup A] {ι : Type*}
    (b : Bool) (t : Finset ι) (f : ι → A) :
    withSign b (∑ i ∈ t, f i) = ∑ i ∈ t, withSign b (f i) := by
  cases b <;> simp [withSign, Finset.sum_neg_distrib]

private theorem gridExpand {A : Type*} [AddCommGroup A] {B C : Type*} {k : ℕ}
    (l : List B) (f : B → Fin k → C) (g : C → A) :
    ((l.flatMap fun x ↦ List.ofFn (f x)).map g).sum =
      (l.map fun x ↦ ∑ i : Fin k, g (f x i)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [List.flatMap_cons, List.map_ofFn, List.sum_ofFn, ih]

private theorem sum_list_swap {A : Type*} [AddCommGroup A] {B ι : Type*}
    (t : Finset ι) (l : List B) (f : ι → B → A) :
    (∑ i ∈ t, (l.map (f i)).sum) = (l.map fun b ↦ ∑ i ∈ t, f i b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [Finset.sum_add_distrib, ih]

private noncomputable def gridSubdiv (X : TopCat.{u}) (n : ℕ) :
    (singular.obj X).X n ⟶ (singular.obj X).X n :=
  Sigma.desc fun s : SS X n ↦ ((gridTable n).map fun c ↦
    withSign c.1 (basisι X n (gridPrecomp s c.2))).sum

private theorem gridSubdiv_basis (X : TopCat.{u}) (n : ℕ) (s : SS X n) :
    basisι X n s ≫ gridSubdiv X n =
      ((gridTable n).map fun c ↦ withSign c.1 (basisι X n (gridPrecomp s c.2))).sum :=
  Sigma.ι_desc _ _

private theorem gridSubdiv_d (X : TopCat.{u}) (n : ℕ) (hn : n < 3) :
    gridSubdiv X (n + 1) ≫ (singular.obj X).d (n + 1) n =
      (singular.obj X).d (n + 1) n ≫ gridSubdiv X n := by
  apply chain_hom_ext
  intro s
  simp only [← Category.assoc, gridSubdiv_basis, basisι_d, Preadditive.sum_comp,
    Preadditive.zsmul_comp]
  let f := fun c : Grid n (n + 1) ↦ basisι X n (gridPrecomp s c)
  have h := gridBalanced_sum (gridTable_balanced n hn) f
  change ((gridBoundary (gridTable (n + 1))).map fun c ↦ withSign c.1 (f c.2)).sum =
    ((gridEmbeddings (gridTable n)).map fun c ↦ withSign c.1 (f c.2)).sum at h
  unfold gridBoundary gridEmbeddings at h
  rw [gridExpand, gridExpand] at h
  convert h using 1
  · let d := (singular.obj X).d (n + 1) n
    change (Preadditive.rightComp _ d) _ = _
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    change withSign c.1 (basisι X (n + 1) (gridPrecomp s c.2)) ≫ d = _
    simp only [d, withSign_comp, basisι_d,
      withSign_sum, withSign_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [gridPrecomp_face s (gridTable_valid _ c hc)]
  · have hmap (i : Fin (n + 2)) :
        (-1 : ℤ) ^ i.val • ((gridTable n).map (fun c ↦
          withSign c.1 (basisι X n (gridPrecomp ((TopCat.toSSet.obj X).δ i s) c.2)))).sum =
        ((gridTable n).map fun c ↦ (-1 : ℤ) ^ i.val • withSign c.1
          (basisι X n (gridPrecomp ((TopCat.toSSet.obj X).δ i s) c.2))).sum := by
      generalize gridTable n = l
      exact (map_list_sum (DistribSMul.toAddMonoidHom _ ((-1 : ℤ) ^ i.val)) _).trans
        (congrArg List.sum List.map_map)
    simp only [gridSubdiv_basis, hmap, sum_list_swap]
    congr 1
    apply List.map_congr_left
    intro c hc
    apply Finset.sum_congr rfl
    intro i _
    rw [withSign_zsmul, gridPrecomp_embed s (gridTable_valid _ c hc)]


private noncomputable def gridPieces (n r : ℕ) : List C(simplexDomain n, simplexDomain n) :=
  match r with
  | 0 => [ContinuousMap.id _]
  | r + 1 => (gridTable n).flatMap fun c ↦
    (gridPieces n r).map fun p ↦ (gridInterpolate c.2).comp p

private theorem gridPieces_prefix (n r : ℕ) (p : C(simplexDomain n, simplexDomain n))
    (hp : p ∈ gridPieces n r) (x y : simplexDomain n) (k : Fin n) :
    |cumulative (p x) k.castSucc - cumulative (p y) k.castSucc| ≤ (1 / 2 : ℝ) ^ r := by
  induction r generalizing p k with
  | zero =>
    have he : p = ContinuousMap.id _ := by simpa [gridPieces] using hp
    subst p
    have h (z : simplexDomain n) : 0 ≤ cumulative z k.castSucc ∧ cumulative z k.castSucc ≤ 1 :=
      ⟨Finset.sum_nonneg fun i _ ↦ stdSimplex.zero_le z i,
       (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ ↦ stdSimplex.zero_le z i).trans (stdSimplex.sum_eq_one z).le⟩
    simp only [ContinuousMap.id_apply, pow_zero, abs_le]
    constructor <;> linarith [(h x).1, (h x).2, (h y).1, (h y).2]
  | succ r ih =>
    simp only [gridPieces, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨c, hc, q, hq, rfl⟩ := hp
    obtain ⟨l, b, hb⟩ := cumulative_gridInterpolate c.2 (gridTable_valid n c hc)
      (gridTable_halfStep n c hc) k
    simp only [ContinuousMap.comp_apply, hb, pow_succ]
    rw [div_sub_div_same, add_sub_add_left_eq_sub, abs_div]
    norm_num
    linarith [(ih q hq l)]

private theorem weightPrefix_full {n : ℕ} (x : simplexDomain n) :
    weightPrefix x.val (n + 1) = 1 := by
  unfold weightPrefix
  rw [Finset.filter_true_of_mem (fun i _ ↦ i.isLt)]
  exact stdSimplex.sum_eq_one x

private theorem cumulative_eq_prefix {n : ℕ} (x : simplexDomain n) (k : Fin (n + 1)) :
    cumulative x k = weightPrefix x.val (k.val + 1) := by
  simp only [cumulative, weightPrefix]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change i.val ≤ k.val ↔ i.val < k.val + 1
  omega

private theorem gridPieces_dist (n r : ℕ) (p : C(simplexDomain n, simplexDomain n))
    (hp : p ∈ gridPieces n r) (x y : simplexDomain n) :
    dist (p x) (p y) ≤ 2 * (1 / 2 : ℝ) ^ r := by
  have hnon : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
  have hb (j : ℕ) (hj : j ≤ n + 1) :
      |weightPrefix (p x).val j - weightPrefix (p y).val j| ≤ (1 / 2 : ℝ) ^ r := by
    rcases j with _ | j
    · simpa [weightPrefix_zero] using hnon
    by_cases he : j < n
    · simpa only [cumulative_eq_prefix, Fin.val_castSucc] using
        gridPieces_prefix n r p hp x y ⟨j, he⟩
    · have hh : j = n := by omega
      subst j
      simpa [weightPrefix_full] using hnon
  change dist (p x).val (p y).val ≤ 2 * (1 / 2 : ℝ) ^ r
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  rw [Real.dist_eq]
  have h₁ := hb i.val (by omega)
  have h₂ := hb (i.val + 1) (by omega)
  rw [weightPrefix_succ, weightPrefix_succ] at h₂
  have he : (p x).val i - (p y).val i =
      (weightPrefix (p x).val i.val + (p x).val i -
        (weightPrefix (p y).val i.val + (p y).val i)) -
      (weightPrefix (p x).val i.val - weightPrefix (p y).val i.val) := by ring
  rw [he]
  have hh := abs_sub (weightPrefix (p x).val i.val + (p x).val i -
    (weightPrefix (p y).val i.val + (p y).val i))
    (weightPrefix (p x).val i.val - weightPrefix (p y).val i.val)
  linarith

private theorem gridPieces_small {X : Type*} [TopologicalSpace X] {n : ℕ}
    (s : C(simplexDomain n, X)) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ p ∈ gridPieces n r,
      Set.range (s.comp p) ⊆ U ∨ Set.range (s.comp p) ⊆ V := by
  let C : Bool → Set (simplexDomain n) := fun b ↦ s ⁻¹' (if b then U else V)
  have hC (b : Bool) : IsOpen (C b) := by
    cases b
    · exact hV.preimage s.continuous
    · exact hU.preimage s.continuous
  have hcover : Set.univ ⊆ ⋃ b, C b := by
    intro x _
    have hx : s x ∈ U ∪ V := by rw [hUV]; trivial
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hC hcover
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (x := δ / 2) (y := (1 / 2 : ℝ))
    (by positivity) (by norm_num)
  refine ⟨R, fun r hr p hp ↦ ?_⟩
  let z : simplexDomain n := stdSimplex.vertex 0
  obtain ⟨b, hb⟩ := hball (p z) (Set.mem_univ _)
  have hpoint (x : simplexDomain n) : p x ∈ C b := by
    apply hb
    have hdecr : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ R :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    exact Metric.mem_ball.mpr ((gridPieces_dist n r p hp x z).trans_lt (by linarith))
  cases b
  · right
    rintro _ ⟨x, rfl⟩
    exact hpoint x
  · left
    rintro _ ⟨x, rfl⟩
    exact hpoint x

private def simplexIn {X : TopCat.{u}} {n : ℕ} (U : Set X) (s : SS X n) : Prop :=
  Set.range (simplexChart X n s) ⊆ U

private noncomputable def chainSupported {X : TopCat.{u}} {n : ℕ} (P : SS X n → Prop) :
    Submodule ℚ ((singular.obj X).X n) where
  carrier := {z | ∀ s, ¬ P s → chainDegreesEquiv X n z s = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb s hs
    change ∀ s, ¬ P s → chainDegreesEquiv X n a s = 0 at ha
    change ∀ s, ¬ P s → chainDegreesEquiv X n b s = 0 at hb
    rw [map_add, Finsupp.add_apply, ha s hs, hb s hs, add_zero]
  smul_mem' := by
    intro q a h s hs
    change ∀ s, ¬ P s → chainDegreesEquiv X n a s = 0 at h
    rw [map_smul, Finsupp.smul_apply, h s hs, smul_zero]

private theorem basis_supported {X : TopCat.{u}} {n : ℕ} (P : SS X n → Prop)
    (s : SS X n) (hs : P s) (q : ULift.{u} ℚ) :
    basisι X n s q ∈ chainSupported P := by
  classical
  intro t ht
  change chainDegreesEquiv X n (basisι X n s q) t = 0
  rw [chainDegreesEquiv_basis]
  exact Finsupp.single_eq_of_ne (show t ≠ s from fun he ↦ ht (he.symm ▸ hs))

private theorem chainSupported_mono {X : TopCat.{u}} {n : ℕ} {P Q : SS X n → Prop}
    (h : ∀ s, P s → Q s) : chainSupported P ≤ chainSupported Q :=
  fun _ hz s hs ↦ hz s (hs ∘ h s)

private theorem chain_as_sum {X : TopCat.{u}} {n : ℕ} (z : (singular.obj X).X n) :
    z = ∑ s ∈ (chainDegreesEquiv X n z).support,
      basisι X n s (chainDegreesEquiv X n z s) := by
  classical
  apply (chainDegreesEquiv X n).injective
  rw [map_sum]
  change chainDegreesEquiv X n z = ∑ s ∈ (chainDegreesEquiv X n z).support,
    chainDegreesEquiv X n (basisι X n s (chainDegreesEquiv X n z s))
  refine (Finsupp.sum_single (chainDegreesEquiv X n z)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro s _
  exact (chainDegreesEquiv_basis X n s (chainDegreesEquiv X n z s)).symm

private theorem chainSupported_apply {X : TopCat.{u}} {n : ℕ} {P : SS X n → Prop}
    {z : (singular.obj X).X n} (hz : z ∈ chainSupported P) :
    ∀ s ∈ (chainDegreesEquiv X n z).support, P s := by
  classical
  intro s hs
  by_contra he
  exact (Finsupp.mem_support_iff.mp hs) (hz s he)

private theorem chainSupported_split {X : TopCat.{u}} {n : ℕ} {P Q : SS X n → Prop}
    {z : (singular.obj X).X n} (hz : z ∈ chainSupported (fun s ↦ P s ∨ Q s)) :
    ∃ a ∈ chainSupported P, ∃ b ∈ chainSupported Q, z = a + b := by
  classical
  let w := chainDegreesEquiv X n z
  let a := ∑ s ∈ w.support.filter P, basisι X n s (w s)
  let b := ∑ s ∈ w.support.filter (fun s ↦ ¬ P s), basisι X n s (w s)
  refine ⟨a, Submodule.sum_mem _ fun s hs ↦ basis_supported P s (Finset.mem_filter.mp hs).2 _,
    b, Submodule.sum_mem _ fun s hs ↦ ?_, ?_⟩
  · obtain ⟨hs, hnp⟩ := Finset.mem_filter.mp hs
    exact basis_supported Q s ((chainSupported_apply hz s hs).resolve_left hnp) _
  · rw [chain_as_sum z]
    exact (Finset.sum_filter_add_sum_filter_not w.support P _).symm

private theorem chainSupported_inter {X : TopCat.{u}} {n : ℕ} {P Q : SS X n → Prop}
    {z : (singular.obj X).X n} (hp : z ∈ chainSupported P) (hq : z ∈ chainSupported Q) :
    z ∈ chainSupported (fun s ↦ P s ∧ Q s) := by
  classical
  intro s hs
  by_cases h : P s
  · exact hq s (fun k ↦ hs ⟨h, k⟩)
  · exact hp s h

private noncomputable def gridIter (X : TopCat.{u}) (n : ℕ) (r : ℕ) :
    (singular.obj X).X n ⟶ (singular.obj X).X n :=
  match r with
  | 0 => 𝟙 _
  | r + 1 => gridSubdiv X n ≫ gridIter X n r

private theorem gridIter_d (X : TopCat.{u}) (n : ℕ) (hn : n < 3) (r : ℕ) :
    gridIter X (n + 1) r ≫ (singular.obj X).d (n + 1) n =
      (singular.obj X).d (n + 1) n ≫ gridIter X n r := by
  induction r with
  | zero => simp [gridIter]
  | succ r ih =>
    rw [gridIter, gridIter, Category.assoc, ih, ← Category.assoc,
      gridSubdiv_d X n hn, Category.assoc]

private theorem gridIter_basis_mem (X : TopCat.{u}) (n r : ℕ) (P : SS X n → Prop)
    (s : SS X n) (q : ULift.{u} ℚ)
    (h : ∀ p ∈ gridPieces n r, P ((simplexChart X n).symm ((simplexChart X n s).comp p))) :
    gridIter X n r (basisι X n s q) ∈ chainSupported P := by
  induction r generalizing s with
  | zero =>
    have hs := h (ContinuousMap.id _) (by simp [gridPieces])
    simpa [gridIter] using basis_supported P s (by simpa using hs) q
  | succ r ih =>
    change ((basisι X n s ≫ gridSubdiv X n) ≫ gridIter X n r) q ∈ _
    rw [gridSubdiv_basis]
    let l := gridTable n
    have he : ∀ c ∈ l, gridIter X n r
        (withSign c.1 (basisι X n (gridPrecomp s c.2)) q) ∈ chainSupported P := by
      intro c hc
      have hm := ih (gridPrecomp s c.2) (by
        intro p hp
        have hh := h ((gridInterpolate c.2).comp p) (by
          simp only [gridPieces, List.mem_flatMap, List.mem_map]
          exact ⟨c, hc, p, hp, rfl⟩)
        simpa only [gridPrecomp, Equiv.apply_symm_apply, ContinuousMap.comp_assoc] using hh)
      cases hsgn : c.1
      · simpa [withSign, hsgn] using hm
      · simpa [withSign, hsgn] using (chainSupported P).neg_mem hm
    change gridIter X n r ((l.map fun c ↦ withSign c.1
      (basisι X n (gridPrecomp s c.2))).sum q) ∈ _
    have aux (L : List (Bool × Grid n n)) (hL : ∀ c ∈ L, gridIter X n r
        (withSign c.1 (basisι X n (gridPrecomp s c.2)) q) ∈ chainSupported P) :
        gridIter X n r ((L.map fun c ↦ withSign c.1
          (basisι X n (gridPrecomp s c.2))).sum q) ∈ chainSupported P := by
      induction L with
      | nil => simp
      | cons c L ih =>
        simp only [List.map_cons, List.sum_cons]
        change gridIter X n r (_ + _) ∈ _
        rw [map_add]
        exact (chainSupported P).add_mem (hL c (by simp)) (ih fun c hc ↦ hL c (by simp [hc]))
    exact aux l he


private theorem chainSupported_gridIter {X : TopCat.{u}} {n r : ℕ} {U : Set X}
    {z : (singular.obj X).X n} (hz : z ∈ chainSupported (simplexIn U)) :
    gridIter X n r z ∈ chainSupported (simplexIn U) := by
  classical
  conv in z => rw [chain_as_sum z]
  rw [map_sum]
  apply Submodule.sum_mem
  intro s hs
  apply gridIter_basis_mem
  intro p hp
  rintro _ ⟨x, rfl⟩
  exact chainSupported_apply hz s hs ⟨p x, by simp⟩

private theorem exists_gridIter_small {X : TopCat.{u}} {n : ℕ} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (z : (singular.obj X).X n) :
    ∃ r : ℕ, gridIter X n r z ∈ chainSupported (fun s ↦ simplexIn U s ∨ simplexIn V s) := by
  classical
  let S := (chainDegreesEquiv X n z).support
  choose R hR using fun s : SS X n ↦ gridPieces_small (simplexChart X n s) hU hV hUV
  let r := S.sup R
  refine ⟨r, ?_⟩
  conv in z => rw [chain_as_sum z]
  rw [map_sum]
  apply Submodule.sum_mem
  intro s hs
  apply gridIter_basis_mem
  intro p hp
  simpa [simplexIn] using hR s r (Finset.le_sup (f := R) hs) p hp

private theorem chainSupported_d {X : TopCat.{u}} {n : ℕ} {U : Set X}
    {z : (singular.obj X).X (n + 1)} (hz : z ∈ chainSupported (simplexIn U)) :
    (singular.obj X).d (n + 1) n z ∈ chainSupported (simplexIn U) := by
  classical
  conv in z => rw [chain_as_sum z]
  rw [map_sum]
  apply Submodule.sum_mem
  intro s hs
  change (basisι X (n + 1) s ≫ (singular.obj X).d (n + 1) n)
    (chainDegreesEquiv X (n + 1) z s) ∈ _
  rw [basisι_d]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro i _
  apply (chainSupported (simplexIn U)).toAddSubgroup.zsmul_mem
  apply basis_supported
  rintro _ ⟨x, rfl⟩
  exact chainSupported_apply hz s hs ⟨stdSimplex.map i.succAbove x, by rw [simplexChart_face]⟩

private def seam (t : I) : Prop := t = 0 ∨ t = 1

private def seamSetoid : Setoid I where
  r a b := a = b ∨ (seam a ∧ seam b)
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    intro a b h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm, by
    intro a b c h k
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact Or.inr h
    · exact Or.inr ⟨h.1, k.2⟩⟩

private abbrev ParamCircle := Quotient seamSetoid
private def seamMk : C(I, ParamCircle) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
private theorem seamMk_eq : seamMk 0 = seamMk 1 :=
  Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)

private def seamDesc {T : Type*} [TopologicalSpace T] (f : C(I, T)) (h : f 0 = f 1) :
    C(ParamCircle, T) := by
  have hf : ∀ a b, seamSetoid.r a b → f a = f b := by
    intro a b hab
    rcases hab with rfl | ⟨ha, hb⟩
    · rfl
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl
  exact ⟨Quotient.lift f hf, f.continuous.quotient_lift hf⟩

private def simplexLine : C(simplexDomain 1, I) :=
  ⟨fun x ↦ ⟨x 1, stdSimplex.zero_le x 1, stdSimplex.le_one x 1⟩,
    ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _⟩

private theorem simplexLine_face (i : Fin 2) (x : simplexDomain 0) :
    simplexLine (stdSimplex.map i.succAbove x) = if i = 0 then 1 else 0 := by
  apply Subtype.ext
  have hx : x 0 = 1 := by simpa using stdSimplex.sum_eq_one x
  fin_cases i
  · change (stdSimplex.map (0 : Fin 2).succAbove x) 1 = 1
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [show (Finset.univ.filter
      (fun j : Fin 1 ↦ (0 : Fin 2).succAbove j = 1)) = {0} from by decide]
    simpa [hx]
  · change (stdSimplex.map (1 : Fin 2).succAbove x) 1 = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [show (Finset.univ.filter
      (fun j : Fin 1 ↦ (1 : Fin 2).succAbove j = 1)) = ∅ from by decide]
    simp

private noncomputable def paramEdge : SS (TopCat.of ParamCircle) 1 :=
  (simplexChart _ 1).symm (seamMk.comp simplexLine)

private theorem paramEdge_boundary (q : ULift.{0} ℚ) :
    (singular.obj (TopCat.of ParamCircle)).d 1 0 (basisι _ 1 paramEdge q) = 0 := by
  have he : (TopCat.toSSet.obj (TopCat.of ParamCircle)).δ (0 : Fin 2) paramEdge =
      (TopCat.toSSet.obj (TopCat.of ParamCircle)).δ (1 : Fin 2) paramEdge := by
    apply (simplexChart _ 0).injective
    ext x
    rw [simplexChart_face, simplexChart_face]
    simp only [paramEdge, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
    rw [simplexLine_face (0 : Fin 2) x, simplexLine_face (1 : Fin 2) x]
    simpa using seamMk_eq.symm
  have hd := congrArg (fun f : coeff ⟶ (singular.obj (TopCat.of ParamCircle)).X 0 ↦ f q)
    (basisι_d (TopCat.of ParamCircle) 0 paramEdge)
  simpa [Fin.sum_univ_two, he] using hd

private noncomputable def constSimplex (T : TopCat.{u}) (n : ℕ) (x : T) : SS T n :=
  (simplexChart T n).symm (ContinuousMap.const _ x)

private theorem constSimplex_face (T : TopCat.{u}) (n : ℕ) (x : T) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj T).δ i (constSimplex T (n + 1) x) = constSimplex T n x := by
  apply (simplexChart T n).injective
  ext y
  simp [simplexChart_face, constSimplex]

private theorem constSimplex_boundary (T : TopCat.{u}) (x : T) (q : ULift.{u} ℚ) :
    (singular.obj T).d 2 1 (basisι T 2 (constSimplex T 2 x) q) =
      basisι T 1 (constSimplex T 1 x) q := by
  have hd := congrArg (fun f : coeff ⟶ (singular.obj T).X 1 ↦ f q)
    (basisι_d T 1 (constSimplex T 2 x))
  simpa [Fin.sum_univ_three, constSimplex_face] using hd

private theorem nullhomotopic_paramEdge_boundary {T : TopCat}
    (f : TopCat.of ParamCircle ⟶ T) (x : T)
    (H : f.hom.Homotopy (ContinuousMap.const _ x)) (q : ULift.{0} ℚ) :
    ∃ a : (singular.obj T).X 2,
      (singular.obj T).d 2 1 a = (singular.map f).f 1 (basisι _ 1 paramEdge q) := by
  let g : TopCat.of ParamCircle ⟶ T := TopCat.const x
  have H' : TopCat.Homotopy f g := H
  let K := H'.singularChainComplexFunctorObjMap coeff
  let z := basisι (TopCat.of ParamCircle) 1 paramEdge q
  refine ⟨K.hom 1 2 z + basisι T 2 (constSimplex T 2 x) q, ?_⟩
  have hc := K.comm 1
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 by rfl)] at hc
  have hd := congrArg (fun k : (singular.obj (TopCat.of ParamCircle)).X 1 ⟶
    (singular.obj T).X 1 ↦ k.hom z) hc
  have hconst : (singular.map g).f 1 z = basisι T 1 (constSimplex T 1 x) q := by
    change (basisι _ _ _ ≫ (singular.map g).f 1) q = _
    rw [basisι_map]
    congr 2
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at hd
  change (singular.map f).f 1 z = K.hom 0 1
    ((singular.obj (TopCat.of ParamCircle)).d 1 0 z) +
    (singular.obj T).d 2 1 (K.hom 1 2 z) + (singular.map g).f 1 z at hd
  rw [show (singular.obj (TopCat.of ParamCircle)).d 1 0 z = 0 from paramEdge_boundary q,
    map_zero, zero_add, hconst] at hd
  rw [map_add, constSimplex_boundary]
  exact hd.symm

private noncomputable def wildLoop : Path (origin : WildEarring) origin :=
  (reflectPath wildPath).trans wildPath

private theorem wildLoop_class : Path.Homotopic.Quotient.mk wildLoop = wildClass := rfl

private noncomputable def paramWild : C(ParamCircle, WildEarring) :=
  seamDesc wildLoop.toContinuousMap (wildLoop.source.trans wildLoop.target.symm)

private noncomputable def middleHeight : I := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def overlapLoop : C(ParamCircle, Middle) :=
  ⟨fun w ↦ ⟨rawOrbit (middleHeight, freeCenter, paramWild w),
      by change (1 / 2 : ℝ) < 2 / 3 ∧ (1 / 3 : ℝ) < 1 / 2
         constructor <;> norm_num⟩,
    (rawOrbit_quotient.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk paramWild.continuous))).subtype_mk (by
        intro w
        change (1 / 2 : ℝ) < 2 / 3 ∧ (1 / 3 : ℝ) < 1 / 2
        constructor <;> norm_num)⟩

private def lowerInclusion : TopCat.of Middle ⟶ TopCat.of lowerOpen :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

private def upperInclusion : TopCat.of Middle ⟶ TopCat.of upperOpen :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩

private def lowerInOrbit : TopCat.of lowerOpen ⟶ CounterOrbit :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private def upperInOrbit : TopCat.of upperOpen ⟶ CounterOrbit :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def lowerEnd : C(EarringOrbits (ℕ ⊕ ℕ), lowerOpen) := by
  let f : WildEarring → lowerOpen := fun y ↦ ⟨rawOrbit (0, freeCenter, y),
    by change (0 : ℝ) < 2 / 3; norm_num⟩
  have hf (y z : WildEarring) (h : MulAction.orbitRel ℤˣ WildEarring y z) : f y = f z := by
    apply Subtype.ext
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    apply Quotient.sound'
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    exact ⟨g, joinPoint_eq rfl (fun hn ↦ (hn rfl).elim) (fun _ ↦ rfl)⟩
  exact ⟨Quotient.lift f hf,
    (rawOrbit_quotient.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).subtype_mk _ |>.quotient_lift hf⟩

private noncomputable def lowerHeight (t : I) : I :=
  ⟨(1 - (t : ℝ)) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private noncomputable def upperHeight (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private noncomputable def lowerDeform : C(I × ParamCircle, lowerOpen) :=
  ⟨fun p ↦ ⟨rawOrbit (lowerHeight p.1, freeCenter, paramWild p.2), by
      change (1 - (p.1 : ℝ)) / 2 < (2 : ℝ) / 3
      linarith [p.1.property.1]⟩,
    (rawOrbit_quotient.continuous.comp
      ((((continuous_const.sub continuous_fst.subtype_val).div_const 2).subtype_mk _).prodMk
        (continuous_const.prodMk (paramWild.continuous.comp continuous_snd)))).subtype_mk (by
          intro p
          change (1 - (p.1 : ℝ)) / 2 < (2 : ℝ) / 3
          linarith [p.1.property.1])⟩

private noncomputable def upperDeform : C(I × ParamCircle, upperOpen) :=
  ⟨fun p ↦ ⟨rawOrbit (upperHeight p.1, freeCenter, paramWild p.2), by
      change (1 : ℝ) / 3 < (1 + (p.1 : ℝ)) / 2
      linarith [p.1.property.1]⟩,
    (rawOrbit_quotient.continuous.comp
      ((((continuous_const.add continuous_fst.subtype_val).div_const 2).subtype_mk _).prodMk
        (continuous_const.prodMk (paramWild.continuous.comp continuous_snd)))).subtype_mk (by
          intro p
          change (1 : ℝ) / 3 < (1 + (p.1 : ℝ)) / 2
          linarith [p.1.property.1])⟩

private noncomputable def upperEnd : upperOpen :=
  ⟨rawOrbit (1, freeCenter, origin), by change (1 : ℝ) / 3 < 1; norm_num⟩

private theorem upperLoop_nullhomotopic :
    (upperInclusion.hom.comp overlapLoop).Nullhomotopic := by
  refine ⟨upperEnd, ⟨{
    toContinuousMap := upperDeform
    map_zero_left := fun w ↦ ?_
    map_one_left := fun w ↦ ?_ }⟩⟩
  · apply Subtype.ext
    change rawOrbit (upperHeight 0, freeCenter, paramWild w) = rawOrbit (middleHeight, freeCenter, paramWild w)
    rw [show upperHeight 0 = middleHeight from Subtype.ext (by norm_num [upperHeight, middleHeight])]
  · apply Subtype.ext
    change rawOrbit (upperHeight 1, freeCenter, paramWild w) = rawOrbit (1, freeCenter, origin)
    have ht : upperHeight 1 = 1 := Subtype.ext (by norm_num [upperHeight])
    rw [ht]
    exact congrArg Quotient.mk'' (joinPoint_eq rfl (fun _ ↦ rfl) (fun h ↦ (h rfl).elim))

private theorem lowerLoop_nullhomotopic :
    (lowerInclusion.hom.comp overlapLoop).Nullhomotopic := by
  let v : C(ParamCircle, EarringOrbits (ℕ ⊕ ℕ)) :=
    ⟨fun w ↦ Quotient.mk'' (paramWild w), continuous_quotient_mk'.comp paramWild.continuous⟩
  letI := EarringOrbits_contractible (ℕ ⊕ ℕ)
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic (EarringOrbits (ℕ ⊕ ℕ))
  let K : (lowerInclusion.hom.comp overlapLoop).Homotopy (lowerEnd.comp v) := {
    toContinuousMap := lowerDeform
    map_zero_left := fun w ↦ by
      apply Subtype.ext
      change rawOrbit (lowerHeight 0, freeCenter, paramWild w) = rawOrbit (middleHeight, freeCenter, paramWild w)
      rw [show lowerHeight 0 = middleHeight from Subtype.ext (by norm_num [lowerHeight, middleHeight])]
    map_one_left := fun w ↦ by
      apply Subtype.ext
      change rawOrbit (lowerHeight 1, freeCenter, paramWild w) = rawOrbit (0, freeCenter, paramWild w)
      rw [show lowerHeight 1 = 0 from Subtype.ext (by norm_num [lowerHeight])] }
  exact ⟨lowerEnd a, ⟨K.trans ((ContinuousMap.Homotopy.refl lowerEnd).comp
    (H.comp (ContinuousMap.Homotopy.refl v)))⟩⟩

private def subsetInclusion {X : TopCat.{u}} (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def simplexRestrict {X : TopCat.{u}} {U : Set X} {n : ℕ}
    (s : SS X n) (h : simplexIn U s) : SS (TopCat.of U) n :=
  (simplexChart _ n).symm ⟨fun x ↦ ⟨simplexChart X n s x, h ⟨x, rfl⟩⟩,
    (simplexChart X n s).continuous.subtype_mk _⟩

private theorem simplexRestrict_map {X : TopCat.{u}} {U : Set X} {n : ℕ}
    (s : SS X n) (h : simplexIn U s) :
    (TopCat.toSSet.map (subsetInclusion U)).app _ (simplexRestrict s h) = s := by
  apply (simplexChart X n).injective
  rw [simplexChart_map]
  ext x
  simp [simplexRestrict, subsetInclusion]

private theorem simplexIn_map {X : TopCat.{u}} (U : Set X) {n : ℕ}
    (s : SS (TopCat.of U) n) :
    simplexIn U ((TopCat.toSSet.map (subsetInclusion U)).app _ s) := by
  rw [simplexIn, simplexChart_map]
  rintro _ ⟨x, rfl⟩
  exact (simplexChart (TopCat.of U) n s x).property

private theorem simplexInclusion_injective {X : TopCat.{u}} (U : Set X) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map (subsetInclusion U)).app (op ⦋n⦌)) := by
  intro a b h
  apply (simplexChart (TopCat.of U) n).injective
  ext x
  exact congrArg (fun s : SS X n ↦ simplexChart X n s x) h

private theorem chainInclusion_injective {X : TopCat.{u}} (U : Set X) (n : ℕ) :
    Function.Injective ((singular.map (subsetInclusion U)).f n) := by
  classical
  let j := subsetInclusion U
  let f : (singular.obj X).X n ⟶ (singular.obj (TopCat.of U)).X n :=
    Sigma.desc fun s : SS X n ↦
      (if h : simplexIn U s then basisι _ n (simplexRestrict s h) else 0 :
        coeff ⟶ (singular.obj (TopCat.of U)).X n)
  have hf : (singular.map j).f n ≫ f = 𝟙 _ := by
    apply chain_hom_ext
    intro s
    rw [← Category.assoc, basisι_map, Category.comp_id]
    change Sigma.ι (fun _ : SS X n ↦ coeff) _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc, dif_pos (simplexIn_map U s)]
    congr 1
  intro a b hab
  have ha := congrArg (fun g : (singular.obj (TopCat.of U)).X n ⟶ _ ↦ g a) hf
  have hb := congrArg (fun g : (singular.obj (TopCat.of U)).X n ⟶ _ ↦ g b) hf
  exact ha.symm.trans ((congrArg f hab).trans hb)

private theorem chainSupported_inclusion {X : TopCat.{u}} (U : Set X) {n : ℕ}
    (z : (singular.obj (TopCat.of U)).X n) :
    (singular.map (subsetInclusion U)).f n z ∈ chainSupported (simplexIn U) := by
  classical
  conv in z => rw [chain_as_sum z]
  rw [map_sum]
  apply Submodule.sum_mem
  intro s hs
  change (basisι _ _ s ≫ (singular.map (subsetInclusion U)).f n)
    (chainDegreesEquiv (TopCat.of U) n z s) ∈ _
  rw [basisι_map]
  exact basis_supported _ _ (simplexIn_map U s) _

private theorem chainSupported_lift {X : TopCat.{u}} {U : Set X} {n : ℕ}
    {z : (singular.obj X).X n} (h : z ∈ chainSupported (simplexIn U)) :
    ∃ w : (singular.obj (TopCat.of U)).X n, (singular.map (subsetInclusion U)).f n w = z := by
  classical
  let q := chainDegreesEquiv X n z
  let f : (singular.obj X).X n ⟶ (singular.obj (TopCat.of U)).X n :=
    Sigma.desc fun s : SS X n ↦
      (if hs : simplexIn U s then basisι _ n (simplexRestrict s hs) else 0 :
        coeff ⟶ (singular.obj (TopCat.of U)).X n)
  refine ⟨f z, ?_⟩
  conv_lhs => rw [chain_as_sum z]
  rw [map_sum, map_sum]
  conv_rhs => rw [chain_as_sum z]
  apply Finset.sum_congr rfl
  intro s hs
  have he : basisι X n s ≫ f = basisι _ n (simplexRestrict s (chainSupported_apply h s hs)) := by
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc, dif_pos (chainSupported_apply h s hs)]
  change ((basisι X n s ≫ f) ≫ (singular.map (subsetInclusion U)).f n) (q s) = _
  rw [he, basisι_map, simplexRestrict_map]

private theorem gridSubdiv_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    gridSubdiv X n ≫ (singular.map f).f n = (singular.map f).f n ≫ gridSubdiv Y n := by
  apply chain_hom_ext
  intro s
  rw [← Category.assoc, ← Category.assoc, basisι_map, gridSubdiv_basis, gridSubdiv_basis]
  change (Preadditive.rightComp _ ((singular.map f).f n)) _ = _
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  change withSign c.1 (basisι X n (gridPrecomp s c.2)) ≫ _ = _
  rw [withSign_comp, basisι_map]
  congr 2

private theorem gridIter_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n r : ℕ) :
    gridIter X n r ≫ (singular.map f).f n = (singular.map f).f n ≫ gridIter Y n r := by
  induction r with
  | zero => simp [gridIter]
  | succ r ih =>
    rw [gridIter, gridIter, Category.assoc, ih, ← Category.assoc, gridSubdiv_natural, Category.assoc]

private theorem chainMap_boundary_apply {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : K ⟶ L) (n : ℕ) (z : K.X (n + 1)) :
    L.d (n + 1) n (f.f (n + 1) z) = f.f n (K.d (n + 1) n z) :=
  congrArg (fun g : K.X (n + 1) ⟶ L.X n ↦ g z) (f.comm (n + 1) n)

private theorem gridIter_boundary_apply (X : TopCat.{u}) (n : ℕ) (hn : n < 3) (r : ℕ)
    (z : (singular.obj X).X (n + 1)) :
    (singular.obj X).d (n + 1) n (gridIter X (n + 1) r z) =
      gridIter X n r ((singular.obj X).d (n + 1) n z) :=
  congrArg (fun g : (singular.obj X).X (n + 1) ⟶ (singular.obj X).X n ↦ g z)
    (gridIter_d X n hn r)

private theorem overlap_nonboundary {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (z : (singular.obj (TopCat.of (U ∩ V : Set X))).X 1)
    (φ : (singular.obj (TopCat.of (U ∩ V : Set X))).X 1 ⟶ coeff)
    (hφ : (singular.obj (TopCat.of (U ∩ V : Set X))).d 2 1 ≫ φ = 0)
    (hdetect : ∀ r, φ (gridIter (TopCat.of (U ∩ V : Set X)) 1 r z) ≠ 0)
    (A B : (singular.obj X).X 2)
    (hA : A ∈ chainSupported (simplexIn U)) (hB : B ∈ chainSupported (simplexIn V))
    (dA : (singular.obj X).d 2 1 A = (singular.map (subsetInclusion (U ∩ V))).f 1 z)
    (_dB : (singular.obj X).d 2 1 B = (singular.map (subsetInclusion (U ∩ V))).f 1 z)
    (D : (singular.obj X).X 3) : (singular.obj X).d 3 2 D ≠ A - B := by
  intro hD
  obtain ⟨r, hr⟩ := exists_gridIter_small hU hV hUV D
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := chainSupported_split hr
  have hboundary : (singular.obj X).d 3 2 P + (singular.obj X).d 3 2 Q =
      gridIter X 2 r A - gridIter X 2 r B := by
    rw [← map_add, ← hPQ, gridIter_boundary_apply X 2 (by decide), hD, map_sub]
  let C := gridIter X 2 r A - (singular.obj X).d 3 2 P
  have hC : C = gridIter X 2 r B + (singular.obj X).d 3 2 Q := by
    dsimp [C]
    calc
      _ = gridIter X 2 r A - ((singular.obj X).d 3 2 P + (singular.obj X).d 3 2 Q) +
          (singular.obj X).d 3 2 Q := by abel
      _ = _ := by rw [hboundary]; abel
  have hCU : C ∈ chainSupported (simplexIn U) :=
    Submodule.sub_mem _ (chainSupported_gridIter hA) (chainSupported_d hP)
  have hCV : C ∈ chainSupported (simplexIn V) := hC ▸
    Submodule.add_mem _ (chainSupported_gridIter hB) (chainSupported_d hQ)
  have hCuv : C ∈ chainSupported (simplexIn (U ∩ V)) :=
    chainSupported_mono (fun _ h x hx ↦ ⟨h.1 hx, h.2 hx⟩) (chainSupported_inter hCU hCV)
  obtain ⟨E, hE⟩ := chainSupported_lift hCuv
  let j := subsetInclusion (U ∩ V)
  have hEZ : (singular.obj (TopCat.of (U ∩ V : Set X))).d 2 1 E =
      gridIter _ 1 r z := by
    apply chainInclusion_injective (U ∩ V) 1
    rw [← chainMap_boundary_apply, hE]
    change (singular.obj X).d 2 1 C = (gridIter _ 1 r ≫ (singular.map j).f 1) z
    rw [gridIter_natural]
    change (singular.obj X).d 2 1 C = gridIter X 1 r ((singular.map j).f 1 z)
    dsimp [C]
    rw [map_sub, gridIter_boundary_apply X 1 (by decide), dA]
    have hzero : (singular.obj X).d 2 1 ((singular.obj X).d 3 2 P) = 0 :=
      congrArg (fun g : (singular.obj X).X 3 ⟶ (singular.obj X).X 1 ↦ g P)
        ((singular.obj X).d_comp_d 3 2 1)
    rw [hzero, sub_zero]
  apply hdetect r
  rw [← hEZ]
  exact congrArg (fun g : (singular.obj (TopCat.of (U ∩ V : Set X))).X 2 ⟶ coeff ↦ g E) hφ

private theorem earring_joined (x : WildEarring) : Nonempty (Path origin x) := by
  classical
  by_cases hx : x = origin
  · subst x
    exact ⟨Path.refl origin⟩
  have h : ∃ i, x.val i ≠ 0 := by
    by_contra! hn
    exact hx (Subtype.ext (funext hn))
  obtain ⟨i, hi⟩ := h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, circleQuotient r = x.val i := Quotient.exists_rep (x.val i)
  let f (t : I) (j : ℕ ⊕ ℕ) : Circle := if j = i then circleQuotient ((t : ℝ) * r) else 0
  have hmem (t : I) (a b : ℕ ⊕ ℕ) (hab : a ≠ b) : f t a = 0 ∨ f t b = 0 := by
    by_cases ha : a = i
    · exact Or.inr (if_neg (ha ▸ hab.symm))
    · exact Or.inl (if_neg ha)
  refine ⟨{
    toFun := fun t ↦ ⟨f t, hmem t⟩
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun j ↦ ?_) hmem
    source' := ?_
    target' := ?_ }⟩
  · by_cases hj : j = i
    · simp only [f, if_pos hj]
      exact circleQuotient.continuous.comp (continuous_subtype_val.mul continuous_const)
    · simpa only [f, if_neg hj] using (continuous_const : Continuous (fun _ : I ↦ (0 : Circle)))
  · apply Subtype.ext
    funext j
    by_cases hj : j = i
    · change f 0 j = 0
      simp only [f, if_pos hj]
      change circleQuotient (0 * r) = 0
      rw [zero_mul]
      exact (circleQuotient_eq_zero 0).mpr ⟨0, Int.cast_zero⟩
    · exact if_neg hj
  · apply Subtype.ext
    funext j
    change f 1 j = x.val j
    by_cases hj : j = i
    · subst j
      simpa [f] using hr
    · simp only [f, if_neg hj]
      exact ((x.property j i hj).resolve_right hi).symm

private noncomputable def earringAnchor (x : WildEarring) : Path origin x := by
  classical
  by_cases h : x = origin
  · subst x
    exact Path.refl origin
  · exact (earring_joined x).some

private theorem earringAnchor_origin : earringAnchor origin = Path.refl origin := by
  unfold earringAnchor
  split
  · rfl
  · contradiction

private noncomputable def anchoredClass {x y : WildEarring} (p : Path x y) : EarringLoops ℕ :=
  (Path.Homotopic.Quotient.mk (earringAnchor x)).trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (earringAnchor y)).symm)

private theorem anchoredClass_loop (p : Path (origin : WildEarring) origin) :
    anchoredClass p = Path.Homotopic.Quotient.mk p := by
  have h : (Path.refl (origin : WildEarring)).symm = Path.refl origin := by
    apply Path.ext
    rfl
  rw [anchoredClass, earringAnchor_origin, ← Path.Homotopic.Quotient.mk_symm, h]
  simp [Path.Homotopic.Quotient.mk_refl]

open Path.Homotopic.Quotient in
private theorem anchoredClass_trans {x y z : WildEarring} (p : Path x y) (q : Path y z) :
    anchoredClass (p.trans q) = anchoredClass q * anchoredClass p := by
  simp only [anchoredClass, FundamentalGroup.mul_def, mk_trans, ← trans_assoc]
  symm
  rw [trans_assoc ((mk (earringAnchor x)).trans (mk p)) (mk (earringAnchor y)).symm
    (mk (earringAnchor y)), symm_trans, trans_refl]

private noncomputable def pathValue (φ : EarringLoops ℕ →* Multiplicative ℚ)
    {x y : WildEarring} (p : Path x y) : ℚ :=
  (φ (anchoredClass p)).toAdd

private theorem pathValue_homotopic (φ : EarringLoops ℕ →* Multiplicative ℚ)
    {x y : WildEarring} {p q : Path x y} (h : p.Homotopic q) :
    pathValue φ p = pathValue φ q := by
  unfold pathValue anchoredClass
  rw [show Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q from Quotient.sound h]

private theorem pathValue_trans (φ : EarringLoops ℕ →* Multiplicative ℚ)
    {x y z : WildEarring} (p : Path x y) (q : Path y z) :
    pathValue φ (p.trans q) = pathValue φ p + pathValue φ q := by
  rw [pathValue, anchoredClass_trans, map_mul]
  exact add_comm _ _

private theorem pathValue_cast (φ : EarringLoops ℕ →* Multiplicative ℚ)
    {x y x' y' : WildEarring} (p : Path x y) (h₀ : x' = x) (h₁ : y' = y) :
    pathValue φ (p.cast h₀ h₁) = pathValue φ p := by
  cases h₀
  cases h₁
  rfl

private noncomputable def simplexSide {n : ℕ} (a b : simplexDomain n) : Path a b where
  toContinuousMap := (simplexContraction n a).comp
    (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ b))
  source' := simplexContraction_zero n a b
  target' := simplexContraction_one n a b

private noncomputable abbrev simplexEdgeParam : Path
    (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) (stdSimplex.vertex (1 : Fin 2)) :=
  simplexSide _ _

private theorem simplexLine_edgeParam (t : I) : simplexLine (simplexEdgeParam t) = t := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (Pi.single (0 : Fin 2) (M := fun _ ↦ ℝ) 1) 1 +
    (t : ℝ) * (Pi.single (1 : Fin 2) (M := fun _ ↦ ℝ) 1) 1 = t
  simp

private theorem simplexSide_face (i : Fin 3) (t : I) :
    stdSimplex.map i.succAbove (simplexEdgeParam t) =
      simplexSide (stdSimplex.vertex (i.succAbove 0)) (stdSimplex.vertex (i.succAbove 1)) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ i.succAbove
    ((1 - (t : ℝ)) • (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).val +
      (t : ℝ) • (stdSimplex.vertex (S := ℝ) (1 : Fin 2)).val) = _
  rw [map_add, map_smul, map_smul]
  change (1 - (t : ℝ)) • (stdSimplex.map i.succAbove (stdSimplex.vertex (0 : Fin 2))).val +
    (t : ℝ) • (stdSimplex.map i.succAbove (stdSimplex.vertex (1 : Fin 2))).val = _
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex]
  rfl

private noncomputable def singularEdgePath (s : SS (TopCat.of WildEarring) 1) :
    Path (simplexChart _ 1 s (stdSimplex.vertex 0)) (simplexChart _ 1 s (stdSimplex.vertex 1)) :=
  simplexEdgeParam.map (simplexChart _ 1 s).continuous

private noncomputable def triangleSide (s : SS (TopCat.of WildEarring) 2) (a b : Fin 3) :
    Path (simplexChart _ 2 s (stdSimplex.vertex a)) (simplexChart _ 2 s (stdSimplex.vertex b)) :=
  (simplexSide (stdSimplex.vertex a) (stdSimplex.vertex b)).map (simplexChart _ 2 s).continuous

private theorem face_pathValue (φ : EarringLoops ℕ →* Multiplicative ℚ)
    (s : SS (TopCat.of WildEarring) 2) (i : Fin 3) :
    pathValue φ (singularEdgePath ((TopCat.toSSet.obj (TopCat.of WildEarring)).δ i s)) =
      pathValue φ (triangleSide s (i.succAbove 0) (i.succAbove 1)) := by
  let X := TopCat.of WildEarring
  let f := simplexChart X 2 s
  let g := simplexChart X 1 ((TopCat.toSSet.obj X).δ i s)
  have h (x : simplexDomain 1) : g x = f (stdSimplex.map i.succAbove x) :=
    simplexChart_face X s i x
  have h0 : g (stdSimplex.vertex 0) = f (stdSimplex.vertex (i.succAbove 0)) := by
    rw [h, stdSimplex.map_vertex]
  have h1 : g (stdSimplex.vertex 1) = f (stdSimplex.vertex (i.succAbove 1)) := by
    rw [h, stdSimplex.map_vertex]
  let p : Path (g (stdSimplex.vertex 0)) (g (stdSimplex.vertex 1)) := simplexEdgeParam.map g.continuous
  let q : Path (f (stdSimplex.vertex (i.succAbove 0))) (f (stdSimplex.vertex (i.succAbove 1))) :=
    triangleSide s (i.succAbove 0) (i.succAbove 1)
  have hpq : p.cast h0.symm h1.symm = q := by
    apply Path.ext
    funext t
    change g (simplexEdgeParam t) = f (simplexSide _ _ t)
    rw [h, simplexSide_face]
  change pathValue φ p = pathValue φ q
  rw [← hpq, pathValue_cast]

private theorem triangle_pathValue (φ : EarringLoops ℕ →* Multiplicative ℚ)
    (s : SS (TopCat.of WildEarring) 2) :
    pathValue φ (triangleSide s 0 1) + pathValue φ (triangleSide s 1 2) =
      pathValue φ (triangleSide s 0 2) := by
  rw [← pathValue_trans]
  apply pathValue_homotopic
  letI : ContractibleSpace (simplexDomain 2) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨(stdSimplex.vertex 0).val, (stdSimplex.vertex 0).property⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    ((simplexSide (stdSimplex.vertex (0 : Fin 3)) (stdSimplex.vertex 1)).trans
      (simplexSide (stdSimplex.vertex 1) (stdSimplex.vertex 2)))
    (simplexSide (stdSimplex.vertex 0) (stdSimplex.vertex 2))).map (simplexChart _ 2 s)
  simpa [triangleSide] using h

private noncomputable def rationalScalar (r : ℚ) : coeff.{0} ⟶ coeff.{0} :=
  r • 𝟙 _

private theorem rationalScalar_apply (r : ℚ) (q : ULift.{0} ℚ) :
    (rationalScalar r q).down = r * q.down := rfl

private noncomputable def earringCocycle (φ : EarringLoops ℕ →* Multiplicative ℚ) :
    (singular.obj (TopCat.of WildEarring)).X 1 ⟶ coeff.{0} :=
  Sigma.desc (fun s ↦ rationalScalar (pathValue φ (singularEdgePath s)))

private theorem earringCocycle_basis (φ : EarringLoops ℕ →* Multiplicative ℚ)
    (s : SS (TopCat.of WildEarring) 1) :
    basisι _ 1 s ≫ earringCocycle φ = rationalScalar (pathValue φ (singularEdgePath s)) :=
  Sigma.ι_desc _ _

private theorem earringCocycle_boundary (φ : EarringLoops ℕ →* Multiplicative ℚ) :
    (singular.obj (TopCat.of WildEarring)).d 2 1 ≫ earringCocycle φ = 0 := by
  apply chain_hom_ext
  intro s
  simp only [← Category.assoc, basisι_d, Preadditive.sum_comp, Preadditive.zsmul_comp,
    earringCocycle_basis, comp_zero, face_pathValue]
  change (∑ i : Fin 3, (-1 : ℤ) ^ i.val •
    rationalScalar (pathValue φ (triangleSide s (i.succAbove 0) (i.succAbove 1)))) = 0
  rw [Fin.sum_univ_three]
  norm_num
  have h := triangle_pathValue φ s
  change rationalScalar (pathValue φ (triangleSide s 1 2)) +
    -rationalScalar (pathValue φ (triangleSide s 0 2)) +
    rationalScalar (pathValue φ (triangleSide s 0 1)) = 0
  ext q
  change ((ModuleCat.Hom.hom (_ : coeff ⟶ coeff)) q).down = ((ModuleCat.Hom.hom (0 : coeff ⟶ coeff)) q).down
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
    ULift.add_down, ULift.neg_down, rationalScalar_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  change pathValue φ (triangleSide s 1 2) * q.down +
    -(pathValue φ (triangleSide s 0 2) * q.down) +
    pathValue φ (triangleSide s 0 1) * q.down = 0
  rw [← h]
  ring

private def bisectTriangle : Grid 2 1 := ![![2, 0], ![1, 1], ![0, 2]]

private theorem bisectTriangle_middle (x : simplexDomain 1) :
    gridInterpolate (Grid.face (1 : Fin 3) bisectTriangle) x = x := by
  apply stdSimplex.ext
  funext k
  rw [gridInterpolate_apply _ (by decide)]
  fin_cases k <;> simp [Fin.sum_univ_two, Grid.face, bisectTriangle]

private theorem gridSubdiv_one_boundary (X : TopCat.{u}) (s : SS X 1) :
    basisι X 1 s ≫ gridSubdiv X 1 =
      basisι X 1 s + basisι X 2 (gridPrecomp s bisectTriangle) ≫ (singular.obj X).d 2 1 := by
  have hmid : gridPrecomp s (Grid.face (1 : Fin 3) bisectTriangle) = s := by
    apply (simplexChart X 1).injective
    ext x
    simp [gridPrecomp, bisectTriangle_middle]
  rw [gridSubdiv_basis, basisι_d]
  simp only [gridTable, oneGrid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    withSign, Bool.false_eq_true, if_false, add_zero]
  change _ = basisι X 1 s + ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
    basisι X 1 ((TopCat.toSSet.obj X).δ i (gridPrecomp s bisectTriangle))
  simp_rw [gridPrecomp_face s (show Grid.valid bisectTriangle from by decide)]
  rw [Fin.sum_univ_three, hmid]
  change basisι X 1 (gridPrecomp s ![![2, 0], ![1, 1]]) +
    basisι X 1 (gridPrecomp s ![![1, 1], ![0, 2]]) =
    basisι X 1 s + (1 • basisι X 1 (gridPrecomp s ![![1, 1], ![0, 2]]) +
      (-1 : ℤ) • basisι X 1 s + 1 • basisι X 1 (gridPrecomp s ![![2, 0], ![1, 1]]))
  simp only [one_zsmul, neg_one_zsmul]
  abel

private theorem cocycle_gridSubdiv {X : TopCat.{u}}
    (φ : (singular.obj X).X 1 ⟶ coeff)
    (hφ : (singular.obj X).d 2 1 ≫ φ = 0) : gridSubdiv X 1 ≫ φ = φ := by
  apply chain_hom_ext
  intro s
  rw [← Category.assoc, gridSubdiv_one_boundary, Preadditive.add_comp,
    Category.assoc, hφ, comp_zero, add_zero]

private theorem cocycle_gridIter {X : TopCat.{u}}
    (φ : (singular.obj X).X 1 ⟶ coeff)
    (hφ : (singular.obj X).d 2 1 ≫ φ = 0) (r : ℕ) : gridIter X 1 r ≫ φ = φ := by
  induction r with
  | zero => simp [gridIter]
  | succ r ih => rw [gridIter, Category.assoc, ih, cocycle_gridSubdiv φ hφ]

private noncomputable def middleEdge : SS (TopCat.of Middle) 1 :=
  (TopCat.toSSet.map (TopCat.ofHom overlapLoop)).app _ paramEdge

private noncomputable def wildEdgeLift : SS (TopCat.of (FreeSpace × WildEarring)) 1 :=
  (simplexChart _ 1).symm (ContinuousMap.prodMk (ContinuousMap.const _ freeCenter)
    (wildLoop.toContinuousMap.comp simplexLine))

private theorem overlapEdge_lift :
    (TopCat.toSSet.map (TopCat.ofHom overlapExtract)).app _ middleEdge =
      (TopCat.toSSet.map (signQuotientMap (FreeSpace × WildEarring))).app _ wildEdgeLift := by
  apply (simplexChart MiddleOrbit 1).injective
  apply ContinuousMap.ext
  intro t
  simp only [simplexChart_map, middleEdge, paramEdge, wildEdgeLift, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply]
  let p : rawOrbit ⁻¹' (lowerOpen ∩ upperOpen) :=
    ⟨(middleHeight, freeCenter, wildLoop (simplexLine t)), by
      change (1 / 2 : ℝ) < 2 / 3 ∧ (1 / 3 : ℝ) < 1 / 2
      constructor <;> norm_num⟩
  exact overlapExtract_raw p

private def earringProjection : TopCat.of (FreeSpace × WildEarring) ⟶ TopCat.of WildEarring :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

private noncomputable def toOverlapEarring : singular.obj (TopCat.of Middle) ⟶
    singular.obj (TopCat.of WildEarring) :=
  singular.map (TopCat.ofHom overlapExtract) ≫ signTransfer (free_earring_covering (ℕ ⊕ ℕ)) ≫
    singular.map earringProjection

private noncomputable def overlapCocycle (φ : EarringLoops ℕ →* Multiplicative ℚ) :
    (singular.obj (TopCat.of Middle)).X 1 ⟶ coeff.{0} :=
  toOverlapEarring.f 1 ≫ earringCocycle φ

private theorem overlapCocycle_boundary (φ : EarringLoops ℕ →* Multiplicative ℚ) :
    (singular.obj (TopCat.of Middle)).d 2 1 ≫ overlapCocycle φ = 0 := by
  rw [overlapCocycle, ← Category.assoc, ← toOverlapEarring.comm, Category.assoc,
    earringCocycle_boundary, comp_zero]

private noncomputable def simplexOfPath (p : Path (origin : WildEarring) origin) :
    SS (TopCat.of WildEarring) 1 := (simplexChart _ 1).symm (p.toContinuousMap.comp simplexLine)

private theorem pathValue_simplexOfPath (φ : EarringLoops ℕ →* Multiplicative ℚ)
    (p : Path (origin : WildEarring) origin) :
    pathValue φ (singularEdgePath (simplexOfPath p)) = (φ (Path.Homotopic.Quotient.mk p)).toAdd := by
  let f := simplexChart (TopCat.of WildEarring) 1 (simplexOfPath p)
  have hf (t : I) : f (simplexEdgeParam t) = p t := by
    simp [f, simplexOfPath, simplexLine_edgeParam]
  have h0 : f (stdSimplex.vertex 0) = origin := by
    rw [← simplexEdgeParam.source, hf, p.source]
  have h1 : f (stdSimplex.vertex 1) = origin := by
    rw [← simplexEdgeParam.target, hf, p.target]
  have hp : singularEdgePath (simplexOfPath p) = p.cast h0 h1 := by
    apply Path.ext
    funext t
    exact hf t
  rw [hp, pathValue_cast, pathValue, anchoredClass_loop]

private theorem wildEdgeLift_snd :
    (TopCat.toSSet.map earringProjection).app _ wildEdgeLift = simplexOfPath wildLoop := by
  apply (simplexChart (TopCat.of WildEarring) 1).injective
  rfl

private theorem wildEdgeLift_flip_snd :
    (TopCat.toSSet.map earringProjection).app _ (flipSimplex wildEdgeLift) =
      simplexOfPath (reflectPath wildLoop) := by
  apply (simplexChart (TopCat.of WildEarring) 1).injective
  apply ContinuousMap.ext
  intro t
  simp only [simplexChart_map, flipSimplex, simplexOfPath, wildEdgeLift, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply]
  exact smul_reflect _

private noncomputable def middleCycle : (singular.obj (TopCat.of Middle)).X 1 :=
  basisι _ 1 middleEdge (ULift.up 1)

private theorem overlapCocycle_value (φ : EarringLoops ℕ →* Multiplicative ℚ)
    (hφ : ∀ p, φ (reflectLoops p) = φ p) :
    (overlapCocycle φ middleCycle).down = (φ wildClass).toAdd := by
  let T := FreeSpace × WildEarring
  have cov : IsCoveringMap (signQuotientMap T) := free_earring_covering (ℕ ⊕ ℕ)
  have hav : averagedLifts (signLift cov 1 ((TopCat.toSSet.map
      (TopCat.ofHom overlapExtract)).app _ middleEdge)) = averagedLifts wildEdgeLift := by
    apply averagedLifts_eq cov
    rw [signLift_proj, overlapEdge_lift]
  change ((basisι _ 1 middleEdge ≫ ((singular.map (TopCat.ofHom overlapExtract)).f 1 ≫
      signTransferDegree cov 1 ≫ (singular.map earringProjection).f 1) ≫
    earringCocycle φ) (ULift.up 1)).down = _
  simp only [← Category.assoc, basisι_map, signTransferDegree_basis, hav]
  simp only [averagedLifts, Linear.smul_comp, Preadditive.add_comp, basisι_map,
    wildEdgeLift_snd, wildEdgeLift_flip_snd, earringCocycle_basis, pathValue_simplexOfPath]
  rw [← reflectLoops_mk, hφ, wildLoop_class]
  change (1 / 2 : ℚ) * ((φ wildClass).toAdd * 1 + (φ wildClass).toAdd * 1) = _
  ring

private theorem middleCycle_boundary : (singular.obj (TopCat.of Middle)).d 1 0 middleCycle = 0 := by
  have hz : middleCycle =
      (singular.map (TopCat.ofHom overlapLoop)).f 1 (basisι _ 1 paramEdge (ULift.up 1)) :=
    (congrArg (fun f : coeff ⟶ (singular.obj (TopCat.of Middle)).X 1 ↦ f (ULift.up 1))
      (basisι_map (TopCat.ofHom overlapLoop) 1 paramEdge)).symm
  rw [hz, chainMap_boundary_apply, paramEdge_boundary, map_zero]

private theorem exists_counterCycle :
    ∃ Z : (singular.obj CounterOrbit).X 2,
      (singular.obj CounterOrbit).d 2 1 Z = 0 ∧
      ∀ D : (singular.obj CounterOrbit).X 3, (singular.obj CounterOrbit).d 3 2 D ≠ Z := by
  obtain ⟨φ, hreflect, hwild⟩ := exists_reflection_invariant_character
  obtain ⟨a, ⟨H⟩⟩ := lowerLoop_nullhomotopic
  obtain ⟨b, ⟨K⟩⟩ := upperLoop_nullhomotopic
  obtain ⟨P, hP⟩ := nullhomotopic_paramEdge_boundary
    (TopCat.ofHom overlapLoop ≫ lowerInclusion) a H (ULift.up 1)
  obtain ⟨Q, hQ⟩ := nullhomotopic_paramEdge_boundary
    (TopCat.ofHom overlapLoop ≫ upperInclusion) b K (ULift.up 1)
  let A := (singular.map lowerInOrbit).f 2 P
  let B := (singular.map upperInOrbit).f 2 Q
  have dA : (singular.obj CounterOrbit).d 2 1 A =
      (singular.map (subsetInclusion (lowerOpen ∩ upperOpen))).f 1 middleCycle := by
    dsimp only [A]
    rw [chainMap_boundary_apply, hP]
    change (((singular.map (TopCat.ofHom overlapLoop ≫ lowerInclusion)).f 1) ≫
      (singular.map lowerInOrbit).f 1) _ = _
    rw [← HomologicalComplex.comp_f, ← singular.map_comp, Category.assoc]
    change (singular.map (TopCat.ofHom overlapLoop ≫ subsetInclusion _)).f 1 _ = _
    rw [singular.map_comp, HomologicalComplex.comp_f]
    rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply
      (basisι (TopCat.of ParamCircle) 1 paramEdge), basisι_map]
    rfl
  have dB : (singular.obj CounterOrbit).d 2 1 B =
      (singular.map (subsetInclusion (lowerOpen ∩ upperOpen))).f 1 middleCycle := by
    dsimp only [B]
    rw [chainMap_boundary_apply, hQ]
    change (((singular.map (TopCat.ofHom overlapLoop ≫ upperInclusion)).f 1) ≫
      (singular.map upperInOrbit).f 1) _ = _
    rw [← HomologicalComplex.comp_f, ← singular.map_comp, Category.assoc]
    change (singular.map (TopCat.ofHom overlapLoop ≫ subsetInclusion _)).f 1 _ = _
    rw [singular.map_comp, HomologicalComplex.comp_f]
    rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply
      (basisι (TopCat.of ParamCircle) 1 paramEdge), basisι_map]
    rfl
  refine ⟨A - B, by rw [map_sub, dA, dB, sub_self], ?_⟩
  apply overlap_nonboundary lowerOpen_open upperOpen_open lower_upper_cover middleCycle
    (overlapCocycle φ) (overlapCocycle_boundary φ) _ A B
    (chainSupported_inclusion lowerOpen P) (chainSupported_inclusion upperOpen Q) dA dB
  intro r
  have hh := congrArg (fun f : (singular.obj (TopCat.of Middle)).X 1 ⟶ coeff ↦ f middleCycle)
    (cocycle_gridIter (overlapCocycle φ) (overlapCocycle_boundary φ) r)
  change overlapCocycle φ (gridIter _ 1 r middleCycle) = overlapCocycle φ middleCycle at hh
  rw [hh]
  intro hz
  apply hwild
  change (φ wildClass).toAdd = (0 : ℚ)
  rw [← overlapCocycle_value φ hreflect, hz]
  rfl

universe v

private def equivariantOrbitHomeo {G H : Type*} [Group G] [Group H]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction H Y]
    (e : X ≃ₜ Y) (f : G ≃* H) (he : ∀ (g : G) (x : X), e (g • x) = f g • e x) :
    Quotient (MulAction.orbitRel G X) ≃ₜ Quotient (MulAction.orbitRel H Y) := by
  have hrel (a b : X) : MulAction.orbitRel G X a b ↔ MulAction.orbitRel H Y (e a) (e b) := by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨f g, (he g b).symm.trans (congrArg e hg)⟩
    · rintro ⟨h, hh⟩
      refine ⟨f.symm h, e.injective ?_⟩
      rw [he, f.apply_symm_apply, hh]
  refine { toEquiv := Quotient.congr e.toEquiv hrel
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp e.continuous
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp e.symm.continuous

private noncomputable def simplexEquivHomeo {X : TopCat.{u}} {Y : TopCat.{v}}
    (e : X ≃ₜ Y) (n : ℕ) : SS X n ≃ SS Y n :=
  (simplexChart X n).trans <| Equiv.trans
    { toFun := fun s ↦ (⟨e, e.continuous⟩ : C(X, Y)).comp s
      invFun := fun s ↦ (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp s
      left_inv := fun s ↦ ContinuousMap.ext (fun x ↦ e.symm_apply_apply (s x))
      right_inv := fun s ↦ ContinuousMap.ext (fun x ↦ e.apply_symm_apply (s x)) }
    (simplexChart Y n).symm

private theorem simplexEquivHomeo_face {X : TopCat.{u}} {Y : TopCat.{v}}
    (e : X ≃ₜ Y) {n : ℕ} (s : SS X (n + 1)) (i : Fin (n + 2)) :
    simplexEquivHomeo e n ((TopCat.toSSet.obj X).δ i s) =
      (TopCat.toSSet.obj Y).δ i (simplexEquivHomeo e (n + 1) s) := by
  apply (simplexChart Y n).injective
  ext x : 1
  rw [simplexChart_face]
  change simplexChart Y n ((simplexChart Y n).symm _) x =
    simplexChart Y (n + 1) ((simplexChart Y (n + 1)).symm _) _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change e (simplexChart X n ((TopCat.toSSet.obj X).δ i s) x) =
    e (simplexChart X (n + 1) s (stdSimplex.map i.succAbove x))
  rw [simplexChart_face]

private noncomputable def coeffULiftEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ULift.{v} ℚ :=
  ULift.moduleEquiv.trans ULift.moduleEquiv.symm

private noncomputable def chainEquivHomeo {X : TopCat.{u}} {Y : TopCat.{v}}
    (e : X ≃ₜ Y) (n : ℕ) : (singular.obj X).X n ≃ₗ[ℚ] (singular.obj Y).X n :=
  (chainDegreesEquiv X n).trans
    ((Finsupp.lcongr (simplexEquivHomeo e n) coeffULiftEquiv).trans (chainDegreesEquiv Y n).symm)

private theorem chainEquivHomeo_basis {X : TopCat.{u}} {Y : TopCat.{v}}
    (e : X ≃ₜ Y) (n : ℕ) (s : SS X n) (q : ULift.{u} ℚ) :
    chainEquivHomeo e n (basisι X n s q) =
      basisι Y n (simplexEquivHomeo e n s) (coeffULiftEquiv q) := by
  classical
  apply (chainDegreesEquiv Y n).injective
  change chainDegreesEquiv Y n ((chainDegreesEquiv Y n).symm
    (Finsupp.lcongr _ _ (chainDegreesEquiv X n (basisι X n s q)))) = _
  rw [LinearEquiv.apply_symm_apply, chainDegreesEquiv_basis, chainDegreesEquiv_basis,
    Finsupp.lcongr_single]

private theorem basis_boundary_sum {X : TopCat.{u}} (n : ℕ) (s : SS X (n + 1)) (q : ULift.{u} ℚ) :
    (singular.obj X).d (n + 1) n (basisι X (n + 1) s q) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • basisι X n ((TopCat.toSSet.obj X).δ i s) q := by
  change (basisι X (n + 1) s ≫ (singular.obj X).d (n + 1) n) q = _
  rw [basisι_d]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]

private theorem chainEquivHomeo_d {X : TopCat.{u}} {Y : TopCat.{v}}
    (e : X ≃ₜ Y) (n : ℕ) (z : (singular.obj X).X (n + 1)) :
    chainEquivHomeo e n ((singular.obj X).d (n + 1) n z) =
      (singular.obj Y).d (n + 1) n (chainEquivHomeo e (n + 1) z) := by
  classical
  have h (s : SS X (n + 1)) (q : ULift.{u} ℚ) :
      chainEquivHomeo e n ((singular.obj X).d (n + 1) n (basisι X (n + 1) s q)) =
        (singular.obj Y).d (n + 1) n (chainEquivHomeo e (n + 1) (basisι X (n + 1) s q)) := by
    rw [basis_boundary_sum, chainEquivHomeo_basis, basis_boundary_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, chainEquivHomeo_basis, simplexEquivHomeo_face]
  set w := chainDegreesEquiv X (n + 1) z
  have hz : z = ∑ s ∈ w.support, basisι X (n + 1) s (w s) := chain_as_sum z
  conv_lhs => arg 2; arg 2; rw [hz]
  conv_rhs => arg 2; arg 2; rw [hz]
  simp only [map_sum, h]

private theorem nonzero_cohomology_homeo_of_cycle {X : TopCat.{u}} {Y : TopCat.{v}}
    (e : X ≃ₜ Y) (n : ℕ) (z : (singular.obj X).X (n + 1))
    (hz : (singular.obj X).d (n + 1) n z = 0)
    (hn : ∀ y : (singular.obj X).X (n + 2), (singular.obj X).d (n + 2) (n + 1) y ≠ z) :
    ¬ IsZero ((rationalCohomology (n + 1)).obj (op Y)) := by
  apply nonzero_cohomology_of_cycle Y n (chainEquivHomeo e (n + 1) z)
  · rw [← chainEquivHomeo_d, hz, map_zero]
  · intro y hy
    obtain ⟨x, rfl⟩ := (chainEquivHomeo e (n + 2)).surjective y
    rw [← chainEquivHomeo_d] at hy
    exact hn x ((chainEquivHomeo e (n + 1)).injective hy)

open scoped Topology in
private theorem sign_covering_of_coordinate {T : Type u} [TopologicalSpace T] [MulAction ℤˣ T]
    [ContinuousConstSMul ℤˣ T] {J : Type*} (k : T → J → ℝ)
    (hk : Continuous k) (hn : ∀ p, k p ≠ 0) (hflip : ∀ p, k ((-1 : ℤˣ) • p) = -k p) :
    IsCoveringMap (signQuotientMap T) := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  let f : T → Quotient (MulAction.orbitRel ℤˣ T) := Quotient.mk _
  have hdetect (p : T) : ∃ i, k p i ≠ 0 := by
    by_contra! h
    exact hn p (funext h)
  have hd (p : T) : ∃ U ∈ 𝓝 p, ∀ g : ℤˣ, ((g • ·) '' U ∩ U).Nonempty → g • p = p := by
    obtain ⟨i, hi⟩ := hdetect p
    let U : Set T := {q | 0 < k p i * k q i}
    have hU : IsOpen U := isOpen_lt continuous_const
      (continuous_const.mul ((continuous_apply i).comp hk))
    refine ⟨U, hU.mem_nhds (mul_self_pos.mpr hi), ?_⟩
    intro g hg
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ _
    · obtain ⟨r, ⟨q, hq, rfl⟩, hr⟩ := hg
      change 0 < k p i * k q i at hq
      change 0 < k p i * k ((-1 : ℤˣ) • q) i at hr
      rw [hflip, Pi.neg_apply, mul_neg] at hr
      linarith
  have hu : f '' {e | MulAction.stabilizer ℤˣ e = ⊥} = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      refine ⟨p, (Subgroup.eq_bot_iff_forall _).mpr (fun g hg ↦ ?_), rfl⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · rfl
      · obtain ⟨i, hi⟩ := hdetect p
        have he := congrArg (fun x : T ↦ k x i)
          (MulAction.mem_stabilizer_iff.mp hg)
        change k ((-1 : ℤˣ) • p) i = _ at he
        rw [hflip, Pi.neg_apply] at he
        exact (hi (by linarith)).elim
  rw [← hu]
  exact isQuotientMap_quotient_mk'.isCoveringMapOn_of_smul_disjoint Quotient.eq'' hd

private noncomputable def liftedPrimitiveSimplicial : homogeneousBar (ULift.{u} ℤˣ) ⟶
    TopCat.toSSet.obj (TopCat.of (ULift.{u} PrimitiveSpace)) where
  app n := ↾fun g ↦ ((TopCat.of (ULift.{u} PrimitiveSpace)).toSSetObjEquiv n).symm
    ⟨fun w ↦ ULift.up (primitiveSimplex (fun i ↦ (g i).down) w),
      continuous_uliftUp.comp (primitiveSimplex (fun i ↦ (g i).down)).continuous⟩
  naturality n m f := by
    ext g
    apply ((TopCat.of (ULift.{u} PrimitiveSpace)).toSSetObjEquiv m).injective
    ext w : 1
    apply ULift.down_injective
    apply Subtype.ext
    funext s
    let a : Fin (n.unop.len + 1) → ℤˣ := fun i ↦ (g i).down
    change signedPrimitive (a ∘ f.unop.toOrderHom) w s =
      signedPrimitive a (stdSimplex.map f.unop w) s
    calc
      _ = signedPrimitive a (pushWeight f.unop.toOrderHom w) s :=
        (signedPrimitive_push f.unop.toOrderHom a w s).symm
      _ = _ := by
        congr 2
        funext j
        exact (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).symm

private noncomputable def liftedBarPrimitive :
    EG (ULift.{u} ℤˣ) ⟶ TopCat.of (ULift.{u} PrimitiveSpace) :=
  (sSetTopAdj.homEquiv _ _).symm liftedPrimitiveSimplicial

private noncomputable def liftedFlipPrimitive :
    TopCat.of (ULift.{u} PrimitiveSpace) ⟶ TopCat.of (ULift.{u} PrimitiveSpace) :=
  TopCat.ofHom ⟨fun p ↦ ULift.up ⟨-p.down.val, neg_ne_zero.mpr p.down.property⟩,
    continuous_uliftUp.comp (flipPrimitive.hom.continuous.comp continuous_uliftDown)⟩

private theorem liftedBarPrimitive_flip_hom :
    SSet.toTop.map (barTranslate (ULift.up (-1 : ℤˣ) : ULift.{u} ℤˣ)) ≫
      liftedBarPrimitive = liftedBarPrimitive ≫ liftedFlipPrimitive := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [liftedBarPrimitive, Equiv.apply_symm_apply]
  ext n g
  apply ((TopCat.of (ULift.{u} PrimitiveSpace)).toSSetObjEquiv n).injective
  ext w : 1
  apply ULift.down_injective
  apply Subtype.ext
  funext s
  let a : Fin (n.unop.len + 1) → ℤˣ := fun i ↦ (g i).down
  change signedPrimitive (fun i ↦ (-1 : ℤˣ) * a i) w s = -signedPrimitive a w s
  simpa only [neg_one_mul] using signedPrimitive_flip a w s

private noncomputable abbrev liftedSignAction (Y : Type u) [MulAction (ULift.{u} ℤˣ) Y] :
    MulAction ℤˣ Y :=
  MulAction.compHom Y (MulEquiv.ulift.symm : ℤˣ ≃* ULift.{u} ℤˣ).toMonoidHom

private theorem zero_pullback_of_chain_section {T A B : TopCat.{u}} (p : T ⟶ A) (q : A ⟶ B)
    (t : singular.obj A ⟶ singular.obj T) (hsec : t ≫ singular.map p = 𝟙 _)
    (hz : (rationalCohomology 2).map (p ≫ q).op = 0) :
    (rationalCohomology 2).map q.op = 0 := by
  let R := chainDual ⋙ HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) 2
  have h := congrArg (fun f ↦ R.map f.op) hsec
  simp only [CategoryTheory.op_comp, CategoryTheory.op_id, R.map_comp, R.map_id] at h
  change (rationalCohomology 2).map p.op ≫ R.map t.op = 𝟙 _ at h
  rw [op_comp, Functor.map_comp] at hz
  let A' := (rationalCohomology 2).obj (op A)
  let B' := (rationalCohomology 2).obj (op B)
  let T' := (rationalCohomology 2).obj (op T)
  let a : B' ⟶ A' := (rationalCohomology 2).map q.op
  let b : A' ⟶ T' := (rationalCohomology 2).map p.op
  let c : T' ⟶ A' := R.map t.op
  change b ≫ c = 𝟙 A' at h
  change a ≫ b = 0 at hz
  change a = 0
  calc
    a = a ≫ 𝟙 A' := (Category.comp_id a).symm
    _ = (a ≫ b) ≫ c := by rw [← h, Category.assoc]
    _ = 0 := by rw [hz, zero_comp]


private theorem lifted_borel_pullback_zero (X : Type u) [TopologicalSpace X]
    [MulAction (ULift.{u} ℤˣ) X] [ContinuousConstSMul (ULift.{u} ℤˣ) X] [ContractibleSpace X] :
    (rationalCohomology 2).map (borelProjection (ULift.{u} ℤˣ) X).op = 0 := by
  let E := EG (ULift.{u} ℤˣ)
  let T := E × X
  letI : MulAction ℤˣ E := liftedSignAction E
  letI : MulAction ℤˣ X := liftedSignAction X
  letI : ContinuousConstSMul ℤˣ E :=
    ⟨fun g ↦ (SSet.toTop.map (barTranslate (ULift.up g : ULift.{u} ℤˣ))).hom.continuous⟩
  letI : ContinuousConstSMul ℤˣ X :=
    ⟨fun g ↦ continuous_const_smul (ULift.up g : ULift.{u} ℤˣ)⟩
  let e : TopCat.of (Quotient (MulAction.orbitRel ℤˣ T)) ≅ Borel (ULift.{u} ℤˣ) X :=
    TopCat.isoOfHomeo (equivariantOrbitHomeo (Homeomorph.refl T)
      (MulEquiv.ulift.symm : ℤˣ ≃* ULift.{u} ℤˣ) (fun _ _ ↦ rfl))
  let q := borelProjection (ULift.{u} ℤˣ) X
  let p := signQuotientMap T
  let s : TopCat.of T ⟶ TopCat.of X := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let r : TopCat.of X ⟶ OrbitSpace (ULift.{u} ℤˣ) X :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hcomp : (p ≫ e.hom) ≫ q = s ≫ r := rfl
  have hc : IsCoveringMap p := by
    let k (z : T) := (liftedBarPrimitive z.1).down.val
    apply sign_covering_of_coordinate k
      ((continuous_subtype_val.comp continuous_uliftDown).comp
        (liftedBarPrimitive.hom.continuous.comp continuous_fst))
      (fun z ↦ (liftedBarPrimitive z.1).down.property)
    intro z
    exact congrArg (fun x : ULift.{u} PrimitiveSpace ↦ x.down.val)
      (ConcreteCategory.congr_hom liftedBarPrimitive_flip_hom z.1)
  apply zero_pullback_of_chain_section (p ≫ e.hom) q (singular.map e.inv ≫ signTransfer hc)
  · rw [singular.map_comp, ← Category.assoc, Category.assoc (singular.map e.inv),
      signTransfer_section hc, Category.comp_id, ← singular.map_comp, e.inv_hom_id, singular.map_id]
  · rw [hcomp, op_comp, Functor.map_comp, contractible_source_cohomology_two r, zero_comp]

private instance : ContinuousConstSMul (ULift.{u} ℤˣ) (ULift.{u} CounterexampleSpace) where
  continuous_const_smul g :=
    continuous_uliftUp.comp ((continuous_const_smul g.down).comp continuous_uliftDown)

private instance : ContractibleSpace (ULift.{u} CounterexampleSpace) := by
  letI := counterexample_contractible
  exact Homeomorph.ulift.toHomotopyEquiv.contractibleSpace

private theorem lifted_counterexample :
    ¬ IsIso ((rationalCohomology 2).map
      (borelProjection (ULift.{u} ℤˣ) (ULift.{u} CounterexampleSpace)).op) := by
  intro h
  let G := ULift.{u} ℤˣ
  let X := ULift.{u} CounterexampleSpace
  have e : CounterOrbit ≃ₜ OrbitSpace G X :=
    equivariantOrbitHomeo Homeomorph.ulift.symm MulEquiv.ulift.symm (fun _ _ ↦ rfl)
  obtain ⟨z, hz, hn⟩ := exists_counterCycle
  have hp := nonzero_cohomology_homeo_of_cycle e 1 z hz hn
  apply hp
  rw [IsZero.iff_id_eq_zero]
  let p := (rationalCohomology 2).map (borelProjection G X).op
  letI : IsIso p := h
  have hzero : p = 0 := lifted_borel_pullback_zero X
  calc
    𝟙 _ = p ≫ inv p := (IsIso.hom_inv_id p).symm
    _ = 0 ≫ inv p := congrArg (fun f ↦ f ≫ inv p) hzero
    _ = 0 := zero_comp

end OMA.MO285804

open OMA.MO285804 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285804.main) := by
  intro h
  letI : TopologicalSpace (ULift ℤˣ) := ⊥
  letI : @DiscreteTopology (ULift ℤˣ) ⊥ := discreteTopology_bot _
  letI : ProperSMul (ULift ℤˣ) (ULift CounterexampleSpace) := proper_of_finite
  exact lifted_counterexample (h (ULift ℤˣ) (ULift CounterexampleSpace) (fun _ ↦ inferInstance) 2)
