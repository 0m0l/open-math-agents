import OMAStatements.S_mo_406199

section

open CategoryTheory AlgebraicTopology OMA.S_mo_406199
open scoped Simplicial

namespace MO406199

noncomputable section

abbrev chains := (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

variable {X : Type} [TopologicalSpace X]

theorem finite_homology [PathConnectedSpace X]
    (h : ∀ n : ℕ, 0 < n → Subsingleton (homology X n)) (n : ℕ) :
    Module.Finite ℤ (homology X n) := by
  cases n with
  | zero =>
    let e := asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))
    exact Module.Finite.equiv e.symm.toLinearEquiv
  | succ n =>
    have := h _ (Nat.succ_pos n)
    infer_instance

structure Exhaustion (X : Type) [TopologicalSpace X] where
  U : ℕ → Set X
  mono : Monotone U
  isOpen : ∀ i, IsOpen (U i)
  cover : ⋃ i, U i = Set.univ

namespace Exhaustion

variable (T : Exhaustion X)

theorem contains {K : Set X} (h : IsCompact K) : ∃ i, K ⊆ T.U i :=
  h.elim_directed_cover T.U T.isOpen (by rw [T.cover]; exact Set.subset_univ _) T.mono.directed_le

abbrev inc (i : ℕ) : TopCat.of (T.U i) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance (i : ℕ) : Mono (T.inc i) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

theorem simplex_lift (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ i, ∃ (y : (TopCat.toSSet.obj (TopCat.of (T.U i))) _⦋n⦌),
      (TopCat.toSSet.map (T.inc i)).app (.op ⦋n⦌) y = x := by
  let σ := (TopCat.of X).toSSetObjEquiv (.op ⦋n⦌) x
  obtain ⟨i, hi⟩ := T.contains (isCompact_range σ.continuous)
  refine ⟨i, ((TopCat.of (T.U i)).toSSetObjEquiv (.op ⦋n⦌)).symm
    ⟨fun t => ⟨σ t, hi ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ?_⟩
  apply ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌)).injective
  ext t
  rfl

abbrev stageMap (i : ℕ) := chains.map (T.inc i)

theorem range_mono (n : ℕ) :
    Monotone (fun i => LinearMap.range ((T.stageMap i).f n).hom) := by
  intro i j hij x hx
  obtain ⟨y, rfl⟩ := hx
  let f : TopCat.of (T.U i) ⟶ TopCat.of (T.U j) :=
    TopCat.ofHom ⟨Set.inclusion (T.mono hij), continuous_inclusion _⟩
  refine ⟨(chains.map f).f n y, ?_⟩
  change ((chains.map f ≫ chains.map (T.inc j)).f n) y = _
  rw [← Functor.map_comp]
  rfl

private theorem range_cover {R : Type} [Ring R] {A : ModuleCat.{0} R}
    {B : ℕ → ModuleCat.{0} R} (f : ∀ i, B i ⟶ A)
    (mono : Monotone (fun i => LinearMap.range (f i).hom))
    (he : ∀ (C : ModuleCat.{0} R) (q : A ⟶ C), (∀ i, f i ≫ q = 0) → q = 0)
    (z : A) : ∃ i, ∃ y, f i y = z := by
  let S : Submodule R A := ⨆ i, LinearMap.range (f i).hom
  let q : A ⟶ ModuleCat.of R (A ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := by
    apply he
    intro i
    ext y
    change Submodule.Quotient.mk ((f i) y) = (0 : A ⧸ S)
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact (le_iSup (fun j => LinearMap.range (f j).hom) i) ⟨y, rfl⟩
  have hz : z ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change q z = 0
    rw [hq]
    rfl
  exact (Submodule.mem_iSup_of_directed _ mono.directed_le).mp hz

theorem chain_lift (n : ℕ) (z : (chains.obj (TopCat.of X)).X n) :
    ∃ i, ∃ y, (T.stageMap i).f n y = z := by
  refine range_cover (fun i => (T.stageMap i).f n) (T.range_mono n) ?_ z
  intro C q hz
  ·
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of X))
      (R := ModuleCat.of ℤ ℤ) (n := n)
    intro x
    obtain ⟨i, y, rfl⟩ := T.simplex_lift n x
    rw [← SSet.ι_chainComplexMap_f]
    erw [Category.assoc, Limits.comp_zero]
    change _ ≫ (T.stageMap i).f n ≫ q = _
    erw [hz, Limits.comp_zero]

end Exhaustion

theorem exact_of_lift {A : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    {B : ℕ → ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : ∀ i, B i ⟶ A)
    [∀ i, Mono (f i)] (n : ℕ)
    (lift : ∀ z : A.X n, ∃ i, ∃ y, (f i).f n y = z)
    (h : ∀ i, (B i).ExactAt n) : A.ExactAt n := by
  let j := (ComplexShape.down ℕ).prev n
  let k := (ComplexShape.down ℕ).next n
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
  change ∀ z : A.X n, A.d n k z = 0 → ∃ w, A.d j n w = z
  intro z hz
  obtain ⟨i, y, rfl⟩ := lift z
  have he := h i
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff] at he
  change ∀ y : (B i).X n, (B i).d n k y = 0 → ∃ w, (B i).d j n w = y at he
  have hy : (B i).d n k y = 0 := by
    apply (ModuleCat.mono_iff_injective ((f i).f k)).mp inferInstance
    rw [map_zero, ← ModuleCat.comp_apply, ← (f i).comm, ModuleCat.comp_apply]
    exact hz
  obtain ⟨w, hw⟩ := he y hy
  refine ⟨(f i).f j w, ?_⟩
  rw [← ModuleCat.comp_apply, (f i).comm, ModuleCat.comp_apply, hw]

theorem homology_vanish_iff (X : Type) [TopologicalSpace X] (n : ℕ) :
    Subsingleton (homology X n) ↔ (chains.obj (TopCat.of X)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  rfl

theorem Exhaustion.vanish (T : Exhaustion X) (n : ℕ)
    (h : ∀ i, Subsingleton (homology (T.U i) n)) : Subsingleton (homology X n) := by
  rw [homology_vanish_iff]
  exact exact_of_lift T.stageMap n (T.chain_lift n)
    (fun i => (homology_vanish_iff _ _).mp (h i))

end

end MO406199

end

section

section

open CategoryTheory Filter

namespace MO406199

theorem not_fg_of_eventually_trivial {G : Type} [Group G]
    {H : ℕ → Type} [∀ i, Group (H i)] (φ : ∀ i, G →* H i)
    (h : ∀ g, ∀ᶠ i in atTop, φ i g = 1)
    (hne : ∀ i, ∃ g, φ i g ≠ 1) : ¬ Group.FG G := by
  intro fg
  obtain ⟨S, hS⟩ := fg.out
  obtain ⟨i, hi⟩ := ((eventually_all_finset S (p := fun g i => φ i g = 1)).mpr
    (fun g _ => h g)).exists
  have hle : (⊤ : Subgroup G) ≤ (φ i).ker := by
    rw [← hS, Subgroup.closure_le]
    exact fun g hg => MonoidHom.mem_ker.mpr (hi g hg)
  obtain ⟨g, hg⟩ := hne i
  exact hg (MonoidHom.mem_ker.mp (hle (Subgroup.mem_top g)))

private theorem transport_detects {C D : Type} [Groupoid C] [Groupoid D] (F : C ⥤ D)
    {x y : C} (p : x ⟶ y) (g : y ⟶ y) (hg : F.map g ≠ 𝟙 (F.obj y)) :
    F.map (p ≫ g ≫ inv p) ≠ 𝟙 (F.obj x) := by
  intro h
  apply hg
  rw [Functor.map_comp, Functor.map_comp] at h
  apply (cancel_epi (F.map p)).mp
  apply (cancel_mono (F.map (inv p))).mp
  rw [Category.assoc, h, Category.comp_id, ← F.map_comp, IsIso.hom_inv_id, F.map_id]

variable {X P E : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace E]

theorem detect_at_base [PathConnectedSpace X] (q : C(X, P)) (x y : X)
    (g : FundamentalGroup X y) (hg : FundamentalGroup.map q y g ≠ 1) :
    ∃ a, FundamentalGroup.map q x a ≠ 1 := by
  let p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  exact ⟨p ≫ g ≫ inv p, transport_detects (FundamentalGroupoid.map q) p g hg⟩

theorem detect_lift {p : E → P} (hp : IsCoveringMap p) (q : C(X, P))
    {y : X} (β : Path y y) {a b : E} (γ : Path a b) (hne : a ≠ b)
    (h : ∀ t, p (γ t) = q (β t)) :
    FundamentalGroup.map q y (FundamentalGroup.fromPath (.mk β)) ≠ 1 := by
  let u : p ⁻¹' {q y} := ⟨a, by simpa using h 0⟩
  let v : p ⁻¹' {q y} := ⟨b, by simpa using h 1⟩
  let δ := (Path.Homotopic.Quotient.mk β).map q
  have hd : hp.monodromy δ u = v := by
    apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ)
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext h)
  intro he
  change δ = Path.Homotopic.Quotient.refl (q y) at he
  rw [he, hp.monodromy_refl] at hd
  exact hne (congrArg Subtype.val hd)

theorem Exhaustion.eventually_trivial (T : Exhaustion X) (q : ℕ → C(X, P))
    (h : ∀ i j, i < j → ∀ y ∈ T.U i, ∀ z ∈ T.U i, q j y = q j z)
    (x : X) (g : FundamentalGroup X x) :
    ∀ᶠ j in atTop, FundamentalGroup.map (q j) x g = 1 := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨i, hi⟩ := T.contains (isCompact_range γ.continuous)
    filter_upwards [eventually_gt_atTop i] with j hj
    have hx : x ∈ T.U i := hi ⟨0, γ.source⟩
    change Path.Homotopic.Quotient.mk (γ.map (q j).continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (q j x))
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext (fun t => h i j hj _ (hi ⟨t, rfl⟩) x hx))

structure Detectors (T : Exhaustion X) (p : E → P) where
  cover : IsCoveringMap p
  pinch : ℕ → C(X, P)
  constant : ∀ i j, i < j → ∀ y ∈ T.U i, ∀ z ∈ T.U i, pinch j y = pinch j z
  witness : ∀ j, ∃ y : X, ∃ β : Path y y, ∃ a b : E, ∃ γ : Path a b,
    a ≠ b ∧ ∀ t, p (γ t) = pinch j (β t)

theorem Detectors.not_fg [PathConnectedSpace X] {T : Exhaustion X} {p : E → P}
    (D : Detectors T p) (x : X) : ¬ Group.FG (FundamentalGroup X x) := by
  refine not_fg_of_eventually_trivial (H := fun j => FundamentalGroup P (D.pinch j x))
    (fun j => FundamentalGroup.map (D.pinch j) x)
    (T.eventually_trivial D.pinch D.constant x) ?_
  intro j
  obtain ⟨y, β, a, b, γ, hne, h⟩ := D.witness j
  exact detect_at_base (D.pinch j) x y _ (detect_lift D.cover _ β γ hne h)

end MO406199

end

open OMA.S_mo_406199
open scoped Manifold Topology

namespace MO406199

noncomputable section

variable {M Q : Type} [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) M]
    {p : M → Q}

def SmoothFibers (p : M → Q) : Prop :=
  ∀ x y, p y = p x → ∃ f : M → M, f x = y ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) f ∧ ∀ z, p (f z) = p z

omit [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) M] in
theorem smooth_inverse_composite (hp : IsLocalHomeomorph p) (hs : SmoothFibers p)
    {x y : M} (hx : p x ∈ (hp.localInverseAt y).source) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) ((hp.localInverseAt y) ∘ p) x := by
  let e := hp.localInverseAt y
  obtain ⟨f, hfx, hf, he⟩ := hs x (e (p x)) (hp.apply_localInverseAt_of_mem hx)
  apply (hf x).congr_of_eventuallyEq
  have ht : f x ∈ e.target := hfx.symm ▸ e.map_source hx
  filter_upwards [hf.continuous.continuousAt (e.open_target.mem_nhds ht),
    hp.continuous.continuousAt (e.open_source.mem_nhds hx)] with z hz hz'
  exact hp.injOn_localInverseAt_target (e.map_source hz') hz
    ((hp.apply_localInverseAt_of_mem hz').trans (he z).symm)

theorem smooth_quotient (hp : IsLocalHomeomorph p) (h : Function.Surjective p)
    (hs : SmoothFibers p) :
    letI : ChartedSpace E3 Q := hp.chartedSpace h
    IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) Q := by
  let : ChartedSpace E3 Q := hp.chartedSpace h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩ z ⟨hz, _⟩
  let x := h.hasRightInverse.choose u
  let y := h.hasRightInverse.choose v
  let c := chartAt E3 x
  let d := chartAt E3 y
  let e := hp.localInverseAt x
  let f := hp.localInverseAt y
  change z ∈ (e.trans c).target ∧ (e.trans c).symm z ∈ (f.trans d).source at hz
  have hz₁ : z ∈ c.target := hz.1.1
  have hz₂ : e.symm (c.symm z) ∈ f.source ∧ f (e.symm (c.symm z)) ∈ d.source := hz.2
  have he : ⇑e.symm = p := hp.localInverseAt_symm x
  rw [he] at hz₂
  have hc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E3)) (x := x)).contMDiffAt
      (c.open_target.mem_nhds hz₁)
  have hd : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) d (f (p (c.symm z))) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E3)) (x := y)).contMDiffAt
      (d.open_source.mem_nhds hz₂.2)
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ _ (d ∘ (f ∘ e.symm) ∘ c.symm) z
  rw [he]
  exact (hd.comp z ((smooth_inverse_composite hp hs hz₂.1).comp z hc)).contDiffAt

end

end MO406199

end

section

open scoped Quaternion
open Quaternion

namespace MO406199.Icosa

noncomputable section

/-- The unit quaternions with the subspace topology and multiplication. -/
abbrev S := Metric.sphere (0 : ℍ) 1

private theorem unit_of_sq {q : ℍ} (h : normSq q = 1) : q ∈ S := by
  rw [mem_sphere_zero_iff_norm]
  rw [normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

/-- Conjugation by this quaternion cyclically permutes the three coordinate axes. -/
def a : S :=
  ⟨⟨1/2, 1/2, 1/2, 1/2⟩, unit_of_sq (by erw [Quaternion.normSq_def']; norm_num)⟩

/-- Conjugation by this quaternion fixes the first vertex of the icosahedron. -/
def b : S :=
  ⟨⟨Real.goldenRatio/2, (Real.goldenRatio-1)/2, 1/2, 0⟩,
    unit_of_sq (by
      erw [Quaternion.normSq_def']; norm_num
      nlinarith [Real.goldenRatio_sq])⟩

theorem a_cube : a ^ 3 = -1 := by
  apply Subtype.ext
  rw [Metric.unitSphere.coe_pow]
  change (a.val ^ 3) = -(1 : ℍ)
  apply Quaternion.ext <;>
    simp only [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_zero,
      Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num [a]

theorem b_fifth : b ^ 5 = -1 := by
  let t := Real.goldenRatio
  let c : ℍ := ⟨(t-1)/2, 1/2, t/2, 0⟩
  let d : ℍ := ⟨-(t-1)/2, 1/2, t/2, 0⟩
  have h₂ : b.val ^ 2 = c := by
    apply Quaternion.ext <;>
      simp only [sq, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, c, t] <;>
      nlinarith [Real.goldenRatio_sq]
  have h₃ : b.val ^ 3 = d := by
    rw [pow_succ, h₂]
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, c, d, t] <;>
      nlinarith [Real.goldenRatio_sq]
  apply Subtype.ext
  rw [Metric.unitSphere.coe_pow]
  change b.val ^ (2 + 3) = -(1 : ℍ)
  rw [pow_add, h₂, h₃]
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    norm_num [c, d, t] <;>
    nlinarith [Real.goldenRatio_sq]

theorem ab_square : (a * b) ^ 2 = -1 := by
  apply Subtype.ext
  rw [Metric.unitSphere.coe_pow]
  have h : (a * b).val.re = 0 := by
    rw [Metric.unitSphere.coe_mul]
    rw [Quaternion.re_mul]
    norm_num [a, b]
    ring
  have hn : ‖(a * b).val‖ = 1 := mem_sphere_zero_iff_norm.mp (a * b).property
  change (a * b).val ^ 2 = -(1 : ℍ)
  rw [Quaternion.sq_eq_neg_normSq.mpr h, normSq_eq_norm_mul_self, hn, one_mul, coe_one]

/-- The subgroup generated by the two chosen lifts of rotations. -/
def G : Subgroup S := Subgroup.closure {a, b}

def genA : G := ⟨a, Subgroup.subset_closure (by simp)⟩
def genB : G := ⟨b, Subgroup.subset_closure (by simp)⟩

theorem a_ne_one : a ≠ 1 := by
  intro he
  have := congrArg (fun x : S => x.val.re) he
  change (1:ℝ)/2 = 1 at this
  norm_num at this

instance : Nontrivial G := ⟨genA, 1, fun h => a_ne_one (congrArg Subtype.val h)⟩

/-- In a commutative group the first relation forces $x=y^2$.
The second then gives $y^6=y^5$. -/
theorem generators_trivial {H : Type*} [CommGroup H] (x y : H)
    (h₁ : x ^ 3 = (x * y) ^ 2) (h₂ : x ^ 3 = y ^ 5) : x = 1 ∧ y = 1 := by
  rw [pow_succ, mul_pow] at h₁
  have hxy : x = y ^ 2 := mul_left_cancel h₁
  rw [hxy, ← pow_mul] at h₂
  have hy : y = 1 := by
    apply mul_left_cancel (a := y ^ 5)
    rw [mul_one, ← pow_succ]
    exact h₂
  exact ⟨by rw [hxy, hy, one_pow], hy⟩

/-- Every homomorphism from the generated subgroup to an abelian group is trivial. -/
theorem perfect {H : Type*} [CommGroup H] (f : G →* H) (g : G) : f g = 1 := by
  have h₁ : genA ^ 3 = (genA * genB) ^ 2 :=
    Subtype.ext (a_cube.trans ab_square.symm)
  have h₂ : genA ^ 3 = genB ^ 5 := Subtype.ext (a_cube.trans b_fifth.symm)
  obtain ⟨ha, hb⟩ := generators_trivial (f genA) (f genB)
    (by rw [← map_pow, ← map_mul, ← map_pow, h₁])
    (by rw [← map_pow, ← map_pow, h₂])
  have hle : G ≤ f.ker.map G.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro u hu
    rcases Set.mem_insert_iff.mp hu with h | h
    · exact ⟨genA, MonoidHom.mem_ker.mpr ha, h.symm⟩
    · exact ⟨genB, MonoidHom.mem_ker.mpr hb, (Set.mem_singleton_iff.mp h).symm⟩
  obtain ⟨v, hv, he⟩ := hle g.property
  exact (congrArg f (show v = g from Subtype.ext he)).symm.trans (MonoidHom.mem_ker.mp hv)

end

end MO406199.Icosa

end

section

open scoped Quaternion
open Quaternion

namespace MO406199.Icosa

noncomputable section

def vertex (i : Fin 6) : ℍ :=
  let t := Real.goldenRatio - 1
  match i.val with
  | 0 => ⟨0,t,1,0⟩
  | 1 => ⟨0,-t,1,0⟩
  | 2 => ⟨0,0,t,1⟩
  | 3 => ⟨0,0,-t,1⟩
  | 4 => ⟨0,1,0,t⟩
  | _ => ⟨0,1,0,-t⟩

theorem vertex0 : vertex 0 = (⟨0,Real.goldenRatio-1,1,0⟩ : ℍ) := rfl
theorem vertex1 : vertex 1 = (⟨0,-(Real.goldenRatio-1),1,0⟩ : ℍ) := rfl
theorem vertex2 : vertex 2 = (⟨0,0,Real.goldenRatio-1,1⟩ : ℍ) := rfl
theorem vertex3 : vertex 3 = (⟨0,0,-(Real.goldenRatio-1),1⟩ : ℍ) := rfl
theorem vertex4 : vertex 4 = (⟨0,1,0,Real.goldenRatio-1⟩ : ℍ) := rfl
theorem vertex5 : vertex 5 = (⟨0,1,0,-(Real.goldenRatio-1)⟩ : ℍ) := rfl

def vertices : Set ℍ := Set.range vertex ∪ Set.range (fun i => -vertex i)

theorem vertices_finite : vertices.Finite := (Set.finite_range _).union (Set.finite_range _)

theorem vertices_neg {v : ℍ} (hv : v ∈ vertices) : -v ∈ vertices := by
  rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · rw [neg_neg]
    exact Or.inl ⟨i, rfl⟩

def rotate (g : S) (v : ℍ) : ℍ := g.val * v * (g⁻¹).val

theorem rotate_one (v : ℍ) : rotate 1 v = v := by
  simp [rotate]

theorem rotate_mul (g h : S) (v : ℍ) : rotate (g * h) v = rotate g (rotate h v) := by
  simp only [rotate, mul_inv_rev, Metric.unitSphere.coe_mul, mul_assoc]

theorem rotate_eq {g : S} {v w : ℍ} (he : g.val * v = w * g.val) :
    rotate g v = w := by
  rw [rotate, he, mul_assoc, ← Metric.unitSphere.coe_mul, mul_inv_cancel,
    Metric.unitSphere.coe_one, mul_one]

theorem rotate_neg (g : S) (v : ℍ) : rotate g (-v) = -rotate g v := by
  rw [rotate, rotate, mul_neg, neg_mul]

set_option maxHeartbeats 1000000 in
theorem a_vertex (i : Fin 6) : rotate a (vertex i) ∈ vertices := by
  fin_cases i
  · left
    refine ⟨2, Eq.symm (rotate_eq ?_)⟩
    change a.val * vertex 0 = vertex 2 * a.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [a, vertex0, vertex2] <;> ring
  · left
    refine ⟨3, Eq.symm (rotate_eq ?_)⟩
    change a.val * vertex 1 = vertex 3 * a.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [a, vertex1, vertex3] <;> ring
  · left
    refine ⟨4, Eq.symm (rotate_eq ?_)⟩
    change a.val * vertex 2 = vertex 4 * a.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [a, vertex2, vertex4] <;> ring
  · left
    refine ⟨5, Eq.symm (rotate_eq ?_)⟩
    change a.val * vertex 3 = vertex 5 * a.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [a, vertex3, vertex5] <;> ring
  · left
    refine ⟨0, Eq.symm (rotate_eq ?_)⟩
    change a.val * vertex 4 = vertex 0 * a.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [a, vertex4, vertex0] <;> ring
  · left
    refine ⟨1, Eq.symm (rotate_eq ?_)⟩
    change a.val * vertex 5 = vertex 1 * a.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [a, vertex5, vertex1] <;> ring

set_option maxHeartbeats 2000000 in
theorem b_vertex (i : Fin 6) : rotate b (vertex i) ∈ vertices := by
  fin_cases i
  · left
    refine ⟨0, Eq.symm (rotate_eq ?_)⟩
    change b.val * vertex 0 = vertex 0 * b.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, vertex0] <;> nlinarith [Real.goldenRatio_sq]
  · left
    refine ⟨2, Eq.symm (rotate_eq ?_)⟩
    change b.val * vertex 1 = vertex 2 * b.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, vertex1, vertex2] <;> nlinarith [Real.goldenRatio_sq]
  · left
    refine ⟨4, Eq.symm (rotate_eq ?_)⟩
    change b.val * vertex 2 = vertex 4 * b.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, vertex2, vertex4] <;> nlinarith [Real.goldenRatio_sq]
  · right
    refine ⟨1, Eq.symm (rotate_eq ?_)⟩
    change b.val * vertex 3 = -vertex 1 * b.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, vertex3, vertex1] <;> nlinarith [Real.goldenRatio_sq]
  · left
    refine ⟨5, Eq.symm (rotate_eq ?_)⟩
    change b.val * vertex 4 = vertex 5 * b.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, vertex4, vertex5] <;> nlinarith [Real.goldenRatio_sq]
  · right
    refine ⟨3, Eq.symm (rotate_eq ?_)⟩
    change b.val * vertex 5 = -vertex 3 * b.val
    apply Quaternion.ext <;>
      simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [b, vertex5, vertex3] <;> nlinarith [Real.goldenRatio_sq]

theorem stable (g : S) (hg : g ∈ G) : Set.MapsTo (rotate g) vertices vertices := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    have h : ∀ i, rotate x (vertex i) ∈ vertices := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact a_vertex
      · exact b_vertex
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h i
    · rw [rotate_neg]
      exact vertices_neg (h i)
  | one =>
    intro v hv
    rwa [rotate_one]
  | mul x y _ _ hx hy =>
    intro v hv
    rw [rotate_mul]
    exact hx (hy hv)
  | inv x _ hx =>
    have hl : Function.LeftInverse (rotate x⁻¹) (rotate x) := by
      intro v
      rw [← rotate_mul, inv_mul_cancel, rotate_one]
    have hb := (vertices_finite.injOn_iff_bijOn_of_mapsTo hx).mp hl.injective.injOn
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hb.surjOn hv
    rwa [hl w]

end

end MO406199.Icosa

end

section

open scoped Quaternion
open Quaternion

namespace MO406199.Icosa

noncomputable section

theorem commutes_of_fixed {g : S} {v : ℍ} (h : rotate g v = v) :
    g.val * v = v * g.val := by
  have hm := congrArg (fun q : ℍ => q * g.val) h
  change g.val * v * (g⁻¹).val * g.val = v * g.val at hm
  rwa [mul_assoc, ← Metric.unitSphere.coe_mul, inv_mul_cancel,
    Metric.unitSphere.coe_one, mul_one] at hm

/-- Fixing the vertices on the three coordinate planes forces each imaginary
component to vanish. The norm then determines the real part up to sign. -/
theorem kernel_sign {g : S} (h : ∀ i, rotate g (vertex i) = vertex i) :
    g = 1 ∨ g = -1 := by
  have hk := congrArg QuaternionAlgebra.imI (commutes_of_fixed (h 0))
  have hi := congrArg QuaternionAlgebra.imJ (commutes_of_fixed (h 2))
  have hj := congrArg QuaternionAlgebra.imK (commutes_of_fixed (h 4))
  erw [Quaternion.imI_mul, Quaternion.imI_mul] at hk
  erw [Quaternion.imJ_mul, Quaternion.imJ_mul] at hi
  erw [Quaternion.imK_mul, Quaternion.imK_mul] at hj
  norm_num [vertex0, vertex2, vertex4] at hi hj hk
  have i : g.val.imI = 0 := by linarith
  have j : g.val.imJ = 0 := by linarith
  have k : g.val.imK = 0 := by linarith
  have hn : ‖g.val‖ = 1 := mem_sphere_zero_iff_norm.mp g.property
  have hr := Quaternion.normSq_eq_norm_mul_self g.val
  rw [Quaternion.normSq_def', i, j, k, hn] at hr
  have hs : g.val.re = 1 ∨ g.val.re = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    nlinarith
  rcases hs with hp | hn
  · left
    exact Subtype.ext (Quaternion.ext _ _ hp i j k)
  · right
    apply Subtype.ext
    change g.val = -(1 : ℍ)
    apply Quaternion.ext <;> simp [hn, i, j, k]

/-- Record the images of one vertex from each antipodal pair. -/
def images (g : G) (i : Fin 6) : vertices :=
  ⟨rotate g.val (vertex i), stable _ g.property (Or.inl ⟨i, rfl⟩)⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem images_fiber (x y : G) (h : images x = images y) :
    y.val = x.val ∨ y.val = -x.val := by
  have hk : ∀ i, rotate (x.val⁻¹ * y.val) (vertex i) = vertex i := by
    intro i
    have he : rotate x.val (vertex i) = rotate y.val (vertex i) :=
      congrArg Subtype.val (congrFun h i)
    rw [rotate_mul, ← he, ← rotate_mul, inv_mul_cancel, rotate_one]
  rcases kernel_sign hk with he | he
  · left
    exact (inv_mul_eq_one.mp he).symm
  · right
    rw [inv_mul_eq_iff_eq_mul] at he
    have hv := congrArg Subtype.val he
    change y.val.val = x.val.val * -(1 : ℍ) at hv
    rw [mul_neg, mul_one] at hv
    exact Subtype.ext hv

/-- The action on the finite vertex set has fibers of size at most two. -/
instance finiteG : Finite G := by
  have : Finite vertices := vertices_finite
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_finite_fibers images (Set.toFinite _)
  rintro _ ⟨x, _, rfl⟩
  apply ((Set.finite_singleton x.val).insert (-x.val)).preimage
    (show Set.InjOn (fun g : G => g.val) _ from Subtype.val_injective.injOn) |>.subset
  intro y hy
  rcases images_fiber x y (show images y = images x from hy.2).symm with he | he
  · exact Or.inr he
  · exact Or.inl he

theorem free (x : S) (g : G) (h : g • x = x) : g = 1 := by
  apply Subtype.ext
  apply mul_right_cancel (b := x)
  change g.val * x = 1 * x
  rwa [one_mul]

/-- Orbit space for free left multiplication on the unit quaternions. -/
abbrev P := MulAction.orbitRel.Quotient G S

abbrev projection : S → P := Quotient.mk (MulAction.orbitRel G S)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem quotient_cover : IsQuotientCoveringMap projection G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem covering : IsCoveringMap projection := quotient_cover.isCoveringMap

theorem hausdorff : T2Space P := by infer_instance

theorem compact : CompactSpace P :=
  quotient_cover.surjective.compactSpace covering.continuous

theorem countable_topology : SecondCountableTopology P :=
  quotient_cover.toIsQuotientMap.secondCountableTopology covering.isOpenMap

theorem path_sphere : PathConnectedSpace S := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [Quaternion.rank_eq_four]
  norm_num

theorem path_quotient : PathConnectedSpace P := by
  have := path_sphere
  exact quotient_cover.surjective.pathConnectedSpace covering.continuous

theorem projection_a : projection a = projection 1 := by
  exact Quotient.sound (show a ∈ MulAction.orbit G (1 : S) from ⟨genA, mul_one a⟩)

end

end MO406199.Icosa

end

section

open OMA.S_mo_406199 EuclideanGeometry Metric
open scoped Topology

namespace MO406199.Collar

noncomputable section

def annulus : Set E3 := {x | 1/2 < ‖x‖ ∧ ‖x‖ < 2}

theorem open_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

abbrev flipPoint := inversion (0 : E3) 1

theorem flip_norm (x : E3) : ‖flipPoint x‖ = 1 / ‖x‖ := by
  simpa only [dist_zero_right, one_pow] using dist_inversion_center (0 : E3) x 1

theorem flip_mem {x : E3} (hx : x ∈ annulus) : flipPoint x ∈ annulus := by
  obtain ⟨h₁, h₂⟩ := hx
  have hp : 0 < ‖x‖ := by linarith
  rw [annulus, Set.mem_ofPred_eq, flip_norm]
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem flip_twice (x : E3) : flipPoint (flipPoint x) = x :=
  inversion_involutive _ one_ne_zero x

theorem smooth_flip : ContDiffOn ℝ (↑(⊤ : ℕ∞)) flipPoint annulus := by
  apply ContDiffOn.inversion (c := fun _ => (0 : E3)) (R := fun _ => 1) (x := id)
    contDiffOn_const contDiffOn_const contDiffOn_id
  intro x hx
  exact norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) hx.1)

def transition : OpenPartialHomeomorph E3 E3 where
  toFun := flipPoint
  invFun := flipPoint
  source := annulus
  target := annulus
  map_source' _ := flip_mem
  map_target' _ := flip_mem
  left_inv' x _ := flip_twice x
  right_inv' x _ := flip_twice x
  open_source := open_annulus
  open_target := open_annulus
  continuousOn_toFun := smooth_flip.continuousOn
  continuousOn_invFun := smooth_flip.continuousOn

def shrink (x : E3) := max 0 (min 1 (‖x‖ - 2)) • x

theorem continuous_shrink : Continuous shrink := by
  unfold shrink
  fun_prop

theorem shrink_inner {x : E3} (hx : ‖x‖ ≤ 2) : shrink x = 0 := by
  rw [shrink, max_eq_left (min_le_of_right_le (sub_nonpos.mpr hx)), zero_smul]

theorem shrink_outer {x : E3} (hx : 3 ≤ ‖x‖) : shrink x = x := by
  rw [shrink, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]

theorem shrink_bound (x : E3) : ‖shrink x‖ ≤ ‖x‖ := by
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact mul_le_of_le_one_left (norm_nonneg x) (max_le zero_le_one (min_le_left _ _))

variable {P : Type} [TopologicalSpace P] (e : OpenPartialHomeomorph P E3)

def patch := e.symm '' closedBall 0 3

open scoped Classical in
def pinch (x : P) : P := if x ∈ e.source then e.symm (shrink (e x)) else x

theorem pinch_outside {x : P} (hx : x ∉ patch e) : pinch e x = x := by
  by_cases hs : x ∈ e.source
  · have h : 3 ≤ ‖e x‖ := by
      by_contra! hn
      exact hx ⟨e x, mem_closedBall_zero_iff.mpr hn.le, e.left_inv hs⟩
    rw [pinch, if_pos hs, shrink_outer h, e.left_inv hs]
  · rw [pinch, if_neg hs]

variable (he : closedBall 0 3 ⊆ e.target)

include he in
theorem pinch_inner {u : E3} (hu : ‖u‖ ≤ 2) : pinch e (e.symm u) = e.symm 0 := by
  have h : u ∈ e.target := he (mem_closedBall_zero_iff.mpr (by linarith))
  rw [pinch, if_pos (e.map_target h), e.right_inv h, shrink_inner hu]

include he in
theorem pinch_continuous [T2Space P] : Continuous (pinch e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ e.source
  · have ht : shrink (e x) ∈ e.target := by
      by_cases h : 3 ≤ ‖e x‖
      · rw [shrink_outer h]
        exact e.map_source hx
      exact he (mem_closedBall_zero_iff.mpr ((shrink_bound _).trans (le_of_not_ge h)))
    have hc : ContinuousAt (e.symm ∘ shrink ∘ e) x :=
      (e.continuousAt_symm ht).comp (f := shrink ∘ e) (x := x)
        (continuous_shrink.continuousAt.comp (f := ⇑e) (x := x) (e.continuousAt hx))
    apply hc.congr
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    change e.symm (shrink (e z)) = pinch e z
    rw [pinch, if_pos hz]
  · have hc : IsClosed (patch e) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed
    have ho : x ∉ patch e := by
      rintro ⟨u, hu, rfl⟩
      exact hx (e.map_target (he hu))
    apply continuousAt_id.congr
    filter_upwards [hc.isOpen_compl.mem_nhds ho] with z hz
    exact (pinch_outside e hz).symm

include he in
theorem pinch_annulus {u : E3} (hu : u ∈ annulus) :
    pinch e (e.symm u) = e.symm 0 :=
  pinch_inner e he hu.2.le

include he in
theorem pinch_annulus_flip {u : E3} (hu : u ∈ annulus) :
    pinch e (e.symm (flipPoint u)) = e.symm 0 :=
  pinch_annulus e he (flip_mem hu)

include he in
theorem patch_compact : IsCompact (patch e) :=
  (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono he)

end

end MO406199.Collar

end

section

open OMA.S_mo_406199
open scoped Quaternion Manifold

namespace MO406199.Icosa

instance quaternion_dim : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem smooth_action (g : G) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) (fun z : S => g • z) := by
  have hc : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℍ) (↑(⊤ : ℕ∞)) (fun z : S => g.val.val * z.val) :=
    (show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : ℍ => g.val.val * z) from
      contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_coe_sphere
  exact hc.codRestrict_sphere (fun z => (g • z : S).property)

theorem smooth_fibers : SmoothFibers projection := by
  intro x y he
  obtain ⟨g, hg⟩ := (show y ∈ MulAction.orbit G x from Quotient.exact he)
  exact ⟨fun z => g • z, hg, smooth_action g, fun z =>
    Quotient.sound (show g • z ∈ MulAction.orbit G z from ⟨g, rfl⟩)⟩

theorem smooth_P : ∃ atlas : ChartedSpace E3 P,
    letI := atlas
    IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) P := by
  let hp := covering.isLocalHomeomorph
  let h := quotient_cover.surjective
  exact ⟨hp.chartedSpace h, smooth_quotient hp h smooth_fibers⟩

theorem finite_preimage {F : Set P} (hF : F.Finite) : (projection ⁻¹' F).Finite := by
  apply Set.Finite.of_finite_fibers projection (hF.subset (Set.image_preimage_subset _ _))
  rintro _ ⟨x, _, rfl⟩
  apply (Set.finite_range (fun g : G => g • x)).subset
  intro y hy
  exact Quotient.exact (show projection y = projection x from hy.2)

theorem avoiding_sphere {U : Set S} (hU : U.Finite) (hu : 1 ∈ U) : IsPathConnected Uᶜ := by
  let e : OpenPartialHomeomorph S E3 := stereographic' 3 (1 : S)
  have ht : e.target = Set.univ := stereographic'_target _
  have hs : e.source = {(1 : S)}ᶜ := stereographic'_source _
  have hi : Function.Injective e.symm := by
    intro x y he
    have hm : ∀ v, v ∈ e.target := fun v => by rw [ht]; exact Set.mem_univ v
    exact e.symm.injOn (hm x) (hm y) he
  have hpre := hU.preimage hi.injOn
  have hr : 1 < Module.rank ℝ E3 := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [E3]
  have hc := hpre.countable.isPathConnected_compl_of_one_lt_rank hr
  have hd : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  have heq : e.symm '' (e.symm ⁻¹' U)ᶜ = Uᶜ := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      have hxs : x ∈ e.source := by
        rw [hs]
        exact fun h => hx ((Set.mem_singleton_iff.mp h).symm ▸ hu)
      exact ⟨e x, show e.symm (e x) ∉ U by rwa [e.left_inv hxs], e.left_inv hxs⟩
  rw [← heq]
  exact hc.image hd

theorem avoiding_loop {F : Set P} (hF : F.Finite) :
    ∃ x : S, ∃ γ : Path x (a * x), ∃ β : Path (projection x) (projection x),
      (∀ t, projection (γ t) = β t) ∧ (∀ t, β t ∉ F) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) ≠ 1 := by
  let U := projection ⁻¹' insert (projection 1) F
  have hc := avoiding_sphere (finite_preimage (hF.insert (projection 1)))
    (show (1 : S) ∈ U from Set.mem_insert _ _)
  obtain ⟨x, hx⟩ := hc.nonempty
  have he : projection (a * x) = projection x :=
    Quotient.sound (show a * x ∈ MulAction.orbit G x from ⟨genA, rfl⟩)
  have hy : a * x ∈ Uᶜ := by
    change projection (a * x) ∉ insert (projection 1) F
    rw [he]
    exact hx
  obtain ⟨γ, hγ⟩ := hc.joinedIn x hx (a * x) hy
  let β := (γ.map covering.continuous).cast rfl he.symm
  refine ⟨x, γ, β, fun _ => rfl, fun t h => hγ t (Or.inr h), ?_⟩
  have hne : x ≠ a * x := by
    intro h
    exact a_ne_one (mul_right_cancel (h.symm.trans (one_mul x).symm))
  have hd := detect_lift covering (ContinuousMap.id P) β γ hne (fun _ => rfl)
  intro hf
  rw [hf, map_one] at hd
  exact hd rfl

theorem essential_loop :
    ∃ β : Path (projection 1) (projection 1),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) ≠ 1 := by
  have := path_sphere
  let γ := PathConnectedSpace.somePath (1 : S) a
  let β := (γ.map covering.continuous).cast rfl projection_a.symm
  refine ⟨β, ?_⟩
  have h := detect_lift covering (ContinuousMap.id P) β γ (Ne.symm a_ne_one) (fun _ => rfl)
  intro he
  rw [he, map_one] at h
  exact h rfl

theorem pi_nontrivial : Nontrivial (FundamentalGroup P (projection 1)) := by
  obtain ⟨β, hβ⟩ := essential_loop
  exact ⟨_, _, hβ⟩

end MO406199.Icosa

namespace MO406199

theorem assemble (M : Type) [topology : TopologicalSpace M] [charts : ChartedSpace E3 M]
    [sm : IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) M] [haus : T2Space M]
    [sc : SecondCountableTopology M] [PathConnectedSpace M]
    (T : Exhaustion M) (D : Detectors T Icosa.projection)
    (h : ∀ i n : ℕ, 0 < n → Subsingleton (homology (T.U i) n)) :
    type_of% @OMA.S_mo_406199.main := by
  have hv : ∀ n : ℕ, 0 < n → Subsingleton (homology M n) :=
    fun n hn => T.vanish n (fun i => h i n hn)
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact ⟨M, topology, charts, sm, haus, sc, inferInstance, finite_homology hv, hv,
    x, D.not_fg x⟩

end MO406199

end

section

open OMA.S_mo_406199
open scoped Topology Manifold

namespace MO406199

noncomputable section

variable {X P E : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace E]

/-- A chain of open pieces with maps to a common space. On each overlap
the earlier map takes the right endpoint value and the later map the left. -/
structure Pieces (X P : Type) [TopologicalSpace X] [TopologicalSpace P] where
  U : ℕ → Set X
  opened : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  left : P
  right : P
  localMap : ∀ i, C(U i, P)
  overlap : ∀ i j, i < j → ∀ x (hi : x ∈ U i) (hj : x ∈ U j),
    j = i + 1 ∧ localMap i ⟨x, hi⟩ = right ∧ localMap j ⟨x, hj⟩ = left

namespace Pieces

variable (A : Pieces X P)

def stages : Exhaustion X where
  U k := ⋃ i ≤ k, A.U i
  mono := by
    intro j k hjk x hx
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i, hi.trans hjk, hx⟩
  isOpen _ := isOpen_iUnion (fun i => isOpen_iUnion (fun _ => A.opened i))
  cover := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨i, hi⟩ := A.cover x
    exact ⟨i, Set.mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩⟩

def branch (k i : ℕ) : C(A.U i, P) :=
  if i < k then ContinuousMap.const _ A.left
  else if k < i then ContinuousMap.const _ A.right
  else A.localMap i

theorem agree_lt (k i j : ℕ) (h : i < j) (x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    A.branch k i ⟨x, hi⟩ = A.branch k j ⟨x, hj⟩ := by
  obtain ⟨rfl, hr, hl⟩ := A.overlap i j h x hi hj
  by_cases h₁ : i + 1 < k
  · rw [branch, branch, if_pos h₁, if_pos (by omega)]
    rfl
  by_cases h₂ : k < i
  · simp only [branch, if_neg (show ¬i < k by omega), if_neg (show ¬i + 1 < k by omega),
      if_pos h₂, if_pos (show k < i + 1 by omega), ContinuousMap.const_apply]
  rcases show k = i ∨ k = i + 1 by omega with rfl | rfl
  · simpa [branch] using hr
  · simpa [branch] using hl.symm

theorem agree (k i j : ℕ) (x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    A.branch k i ⟨x, hi⟩ = A.branch k j ⟨x, hj⟩ := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact A.agree_lt k i j h x hi hj
  · rfl
  · exact (A.agree_lt k j i h x hj hi).symm

def pinch (k : ℕ) : C(X, P) :=
  ContinuousMap.liftCover A.U (A.branch k) (A.agree k)
    (fun x => (A.cover x).imp fun i hi => (A.opened i).mem_nhds hi)

theorem on_piece (k : ℕ) (x : A.U k) : A.pinch k x = A.localMap k x := by
  simp [pinch, branch]

theorem earlier (i j : ℕ) (h : i < j) (x : X) (hx : x ∈ A.stages.U i) :
    A.pinch j x = A.left := by
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp hx
  change A.pinch j (⟨x, hx⟩ : A.U k) = _
  rw [pinch, ContinuousMap.liftCover_coe (i := k) ⟨x, hx⟩, branch, if_pos (lt_of_le_of_lt hk h)]
  rfl

def detectors {p : E → P} (hp : IsCoveringMap p)
    (loops : ∀ i, ∃ y : A.U i, ∃ β : Path y y, ∃ a b : E, ∃ γ : Path a b,
      a ≠ b ∧ ∀ t, p (γ t) = A.localMap i (β t)) :
    Detectors A.stages p where
  cover := hp
  pinch := A.pinch
  constant i j h x hx y hy := (A.earlier i j h x hx).trans (A.earlier i j h y hy).symm
  witness i := by
    obtain ⟨y, β, a, b, γ, hn, he⟩ := loops i
    exact ⟨y.val, β.map continuous_subtype_val, a, b, γ, hn, fun t =>
      (he t).trans (A.on_piece i (β t)).symm⟩

theorem assemble_pieces [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) X]
    [T2Space X] [SecondCountableTopology X] [PathConnectedSpace X]
    (B : Pieces X Icosa.P)
    (loops : ∀ i, ∃ y : B.U i, ∃ β : Path y y, ∃ a b : Icosa.S, ∃ γ : Path a b,
      a ≠ b ∧ ∀ t, Icosa.projection (γ t) = B.localMap i (β t))
    (vanish : ∀ i n : ℕ, 0 < n → Subsingleton (homology (B.stages.U i) n)) :
    type_of% @OMA.S_mo_406199.main :=
  assemble X B.stages (B.detectors Icosa.covering loops) vanish

end Pieces

namespace Collar

variable [T2Space P] (l r : OpenPartialHomeomorph P E3)
    (hl : Metric.closedBall 0 3 ⊆ l.target) (hr : Metric.closedBall 0 3 ⊆ r.target)

def doublePinch (hl : Metric.closedBall 0 3 ⊆ l.target) (hr : Metric.closedBall 0 3 ⊆ r.target) :
    C(P, P) :=
  ⟨pinch r ∘ pinch l, (pinch_continuous r hr).comp (pinch_continuous l hl)⟩

theorem double_outside {x : P} (hx : x ∉ patch l) (hy : x ∉ patch r) :
    doublePinch l r hl hr x = x := by
  change pinch r (pinch l x) = x
  rw [pinch_outside l hx, pinch_outside r hy]

theorem double_left {u : E3} (hu : u ∈ annulus) :
    doublePinch l r hl hr (l.symm u) = pinch r (l.symm 0) := by
  change pinch r (pinch l (l.symm u)) = _
  rw [pinch_annulus l hl hu]

theorem double_right (hd : Disjoint (patch l) (patch r)) {u : E3} (hu : u ∈ annulus) :
    doublePinch l r hl hr (r.symm u) = r.symm 0 := by
  have hx : r.symm u ∈ patch r :=
    ⟨u, mem_closedBall_zero_iff.mpr (hu.2.le.trans (by norm_num)), rfl⟩
  change pinch r (pinch l (r.symm u)) = _
  rw [pinch_outside l (Set.disjoint_left.mp hd.symm hx), pinch_annulus r hr hu]

end Collar

end

end MO406199

end

section

open OMA.S_mo_406199 Metric Topology
open scoped Manifold

namespace MO406199.Collar

noncomputable section

variable {P : Type} [TopologicalSpace P]

structure Port (P : Type) [TopologicalSpace P] where
  e : OpenPartialHomeomorph P E3
  full : closedBall 0 3 ⊆ e.target

namespace Port

variable (a : Port P)

def hole := a.e.symm '' closedBall 0 (1/2)
def cap := a.e.symm '' ball 0 2

theorem small {u : E3} (h : ‖u‖ ≤ 2) : u ∈ a.e.target :=
  a.full (mem_closedBall_zero_iff.mpr (by linarith))

theorem hole_patch : a.hole ⊆ patch a.e :=
  Set.image_mono (closedBall_subset_closedBall (by norm_num))

theorem closed_hole [T2Space P] : IsClosed a.hole :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (a.e.continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans a.full))).isClosed

theorem mem_patch {u : E3} (hu : ‖u‖ ≤ 2) : a.e.symm u ∈ patch a.e :=
  ⟨u, mem_closedBall_zero_iff.mpr (by linarith), rfl⟩

theorem off {u : E3} (hu : ‖u‖ ≤ 2) :
    a.e.symm u ∉ a.hole ↔ 1/2 < ‖u‖ := by
  constructor
  · intro h
    exact lt_of_not_ge fun hn => h ⟨u, mem_closedBall_zero_iff.mpr hn, rfl⟩
  · rintro h ⟨v, hv, he⟩
    have hv' := mem_closedBall_zero_iff.mp hv
    have := a.e.symm.injOn (a.small (by linarith : ‖v‖ ≤ 2)) (a.small hu) he
    exact h.not_ge (this ▸ hv')

end Port

structure Pair (P : Type) [TopologicalSpace P] where
  l : Port P
  r : Port P
  sep : Disjoint (patch l.e) (patch r.e)

def shell : Set E3 := {u | 1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2}

theorem compact_shell : IsCompact shell := by
  apply (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact fun _ hu => mem_closedBall_zero_iff.mpr hu.2

theorem shell_flip {u : E3} (hu : u ∈ shell) : flipPoint u ∈ shell := by
  obtain ⟨h₁, h₂⟩ := hu
  have hp : 0 < ‖u‖ := by linarith
  rw [shell, Set.mem_ofPred_eq, flip_norm]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

namespace Pair

variable (A : Pair P)

def region (i : ℕ) : Set P := {x | x ∉ A.r.hole ∧ (i = 0 ∨ x ∉ A.l.hole)}

theorem opened [T2Space P] (i : ℕ) : IsOpen (A.region i) := by
  cases i with
  | zero => simpa [region, Set.compl_def] using A.r.closed_hole.isOpen_compl
  | succ i => simpa [region, Set.compl_def, Set.inter_def] using
      A.r.closed_hole.isOpen_compl.inter A.l.closed_hole.isOpen_compl

abbrev D := Σ i, A.region i
abbrev pt (x : A.D) : P := x.2.val

def graph : Set (P × P) :=
  (fun u => (A.r.e.symm u, A.l.e.symm (flipPoint u))) '' shell

theorem closed_graph [T2Space P] : IsClosed A.graph := by
  apply IsCompact.isClosed
  apply compact_shell.image_of_continuousOn
  have hf : ContinuousOn flipPoint shell := by
    apply ContDiffOn.continuousOn (𝕜 := ℝ) (n := 1)
    apply ContDiffOn.inversion (c := fun _ => (0 : E3)) (R := fun _ => 1) (x := id)
      contDiffOn_const contDiffOn_const contDiffOn_id
    intro u hu
    have hn : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hu.1)
    exact hn
  exact (A.r.e.continuousOn_symm.mono (fun _ h => A.r.small h.2)).prodMk
    (A.l.e.continuousOn_symm.comp hf fun _ h => A.l.small (shell_flip h).2)

def edge (x y : A.D) := y.1 = x.1 + 1 ∧ (A.pt x, A.pt y) ∈ A.graph

theorem edge_iff (x y : A.D) :
    A.edge x y ↔ y.1 = x.1 + 1 ∧ ∃ u ∈ annulus,
      A.r.e.symm u = A.pt x ∧ A.l.e.symm (flipPoint u) = A.pt y := by
  constructor
  · rintro ⟨hi, u, hu, he⟩
    obtain ⟨hr, hl⟩ := Prod.mk.inj he
    have hr' : A.r.e.symm u ∉ A.r.hole := hr.symm ▸ x.2.property.1
    have hl' : A.l.e.symm (flipPoint u) ∉ A.l.hole := by
      rw [hl]
      exact y.2.property.2.resolve_left (by omega)
    have hb := (A.l.off (shell_flip hu).2).mp hl'
    rw [flip_norm, lt_div_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hu.1)] at hb
    exact ⟨hi, u, ⟨(A.r.off hu.2).mp hr', by linarith⟩, hr, hl⟩
  rintro ⟨hi, u, hu, hr, hl⟩
  exact ⟨hi, u, ⟨hu.1.le, hu.2.le⟩, Prod.ext hr hl⟩

theorem extD {x y : A.D} (hi : x.1 = y.1) (he : A.pt x = A.pt y) : x = y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext he)

theorem unique {x y z : A.D} (h : A.edge x y) (k : A.edge x z) : y = z := by
  obtain ⟨hi, u, hu, hr, hl⟩ := (A.edge_iff _ _).mp h
  obtain ⟨hj, v, hv, hr', hl'⟩ := (A.edge_iff _ _).mp k
  have := A.r.e.symm.injOn (A.r.small hu.2.le) (A.r.small hv.2.le) (hr.trans hr'.symm)
  subst v
  exact A.extD (hi.trans hj.symm) (hl.symm.trans hl')

theorem unique' {x y z : A.D} (h : A.edge x z) (k : A.edge y z) : x = y := by
  obtain ⟨hi, u, hu, hr, hl⟩ := (A.edge_iff _ _).mp h
  obtain ⟨hj, v, hv, hr', hl'⟩ := (A.edge_iff _ _).mp k
  have he := A.l.e.symm.injOn (A.l.small (flip_mem hu).2.le)
    (A.l.small (flip_mem hv).2.le) (hl.trans hl'.symm)
  have := Function.Involutive.injective flip_twice he
  subst v
  exact A.extD (by omega) (hr.symm.trans hr')

theorem terminal {x y z : A.D} (h : A.edge x y) (k : A.edge y z) : False := by
  obtain ⟨_, u, hu, _, hl⟩ := (A.edge_iff _ _).mp h
  obtain ⟨_, v, hv, hr, _⟩ := (A.edge_iff _ _).mp k
  exact Set.disjoint_left.mp A.sep (hl ▸ A.l.mem_patch (flip_mem hu).2.le)
    (show A.pt y ∈ patch A.r.e by rw [← hr]; exact A.r.mem_patch hv.2.le)

def rel : Setoid A.D where
  r x y := x = y ∨ A.edge x y ∨ A.edge y x
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro x y (rfl | h | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro x y z (rfl | h | h) k
      · exact k
      · rcases k with rfl | k | k
        · exact Or.inr (Or.inl h)
        · exact (A.terminal h k).elim
        · exact Or.inl (A.unique' h k)
      · rcases k with rfl | k | k
        · exact Or.inr (Or.inr h)
        · exact Or.inl (A.unique h k)
        · exact (A.terminal k h).elim

abbrev M := Quotient A.rel
abbrev q : A.D → A.M := Quotient.mk A.rel
abbrev put (i : ℕ) : A.region i → A.M := fun x => A.q ⟨i, x⟩

end Pair
end
end MO406199.Collar

end

section

open OMA.S_mo_406199 Metric Topology
open scoped Topology

namespace MO406199.Collar
noncomputable section

variable {P : Type} [TopologicalSpace P]

def Port.cross (a b : Port P) (s : Set P) :=
  a.e.symm '' (annulus ∩ (b.e.symm ∘ flipPoint) ⁻¹' s)

theorem Port.open_cross (a b : Port P) {s : Set P} (hs : IsOpen s) : IsOpen (a.cross b s) := by
  apply a.e.symm.isOpen_image_of_subset_source _ (fun _ h => a.small h.1.2.le)
  have hc : ContinuousOn (b.e.symm ∘ flipPoint) annulus :=
    b.e.continuousOn_symm.comp smooth_flip.continuousOn (fun _ hu => b.small (flip_mem hu).2.le)
  exact hc.isOpen_inter_preimage open_annulus hs

namespace Pair

variable (A : Pair P)

theorem eq_put (i j : ℕ) (x : A.region i) (y : A.region j) :
    A.put i x = A.put j y ↔
      (i = j ∧ x.val = y.val) ∨
      (j = i+1 ∧ ∃ u ∈ annulus, A.r.e.symm u = x.val ∧ A.l.e.symm (flipPoint u) = y.val) ∨
      (i = j+1 ∧ ∃ u ∈ annulus, A.l.e.symm u = x.val ∧ A.r.e.symm (flipPoint u) = y.val) := by
  change A.q ⟨i, x⟩ = A.q ⟨j, y⟩ ↔ _
  have eq : ∀ x y : A.D, A.q x = A.q y ↔ x = y ∨ A.edge x y ∨ A.edge y x :=
    fun x y => @Quotient.eq _ A.rel x y
  rw [eq, A.edge_iff, A.edge_iff]
  refine or_congr ⟨fun h => ⟨congrArg Sigma.fst h, congrArg A.pt h⟩,
    fun h => A.extD h.1 h.2⟩ (or_congr Iff.rfl (and_congr_right fun _ => ?_))
  constructor
  · rintro ⟨u, hu, hr, hl⟩
    exact ⟨_, flip_mem hu, hl, by rw [flip_twice]; exact hr⟩
  rintro ⟨u, hu, hl, hr⟩
  exact ⟨_, flip_mem hu, hr, by rw [flip_twice]; exact hl⟩

theorem injective (i : ℕ) : Function.Injective (A.put i) := by
  intro x y he
  rcases (A.eq_put _ _ _ _).mp he with h | h | h
  · exact Subtype.ext h.2
  · omega
  · omega

theorem cont (i : ℕ) : Continuous (A.put i) :=
  continuous_quot_mk.comp continuous_sigmaMk

variable [T2Space P]

theorem open_put (j : ℕ) : IsOpenMap (A.put j) := by
  intro s hs
  apply isOpen_coinduced.mpr
  apply isOpen_sigma_iff.mpr
  intro i
  change IsOpen (A.put i ⁻¹' (A.put j '' s))
  by_cases he : i = j
  · subst j
    rwa [Set.preimage_image_eq _ (A.injective i)]
  let t : Set P := Subtype.val '' s
  have ht : IsOpen t := (A.opened j).isOpenEmbedding_subtypeVal.isOpenMap _ hs
  have eq : A.put i ⁻¹' (A.put j '' s) =
      {x : A.region i | j = i+1 ∧ x.val ∈ A.r.cross A.l t} ∪
      {x : A.region i | i = j+1 ∧ x.val ∈ A.l.cross A.r t} := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (A.eq_put _ _ _ _).mp hxy.symm with h | ⟨h,u,hu,hr,hl⟩ | ⟨h,u,hu,hl,hr⟩
      · exact (he h.1).elim
      · exact Or.inl ⟨h, u, ⟨hu, y, hy, hl.symm⟩, hr⟩
      · exact Or.inr ⟨h, u, ⟨hu, y, hy, hr.symm⟩, hl⟩
    rintro (⟨h,u,⟨hu,y,hy,hl⟩,hr⟩ | ⟨h,u,⟨hu,y,hy,hr⟩,hl⟩)
    · exact ⟨y, hy, ((A.eq_put _ _ _ _).mpr (Or.inr (Or.inl ⟨h,u,hu,hr,hl.symm⟩))).symm⟩
    · exact ⟨y, hy, ((A.eq_put _ _ _ _).mpr (Or.inr (Or.inr ⟨h,u,hu,hl,hr.symm⟩))).symm⟩
  rw [eq]
  exact (isOpen_const.inter ((A.r.open_cross A.l ht).preimage continuous_subtype_val)).union
    (isOpen_const.inter ((A.l.open_cross A.r ht).preimage continuous_subtype_val))

theorem emb (i : ℕ) : IsOpenEmbedding (A.put i) :=
  .of_continuous_injective_isOpenMap (A.cont i) (A.injective i) (A.open_put i)

theorem quotientMap : IsOpenQuotientMap A.q :=
  ⟨Quotient.mk_surjective, continuous_quot_mk, isOpenMap_sigma.mpr A.open_put⟩

theorem haus : T2Space A.M := by
  have hp : Continuous A.pt := continuous_sigma fun _ => continuous_subtype_val
  have hi : Continuous (Sigma.fst : A.D → ℕ) := continuous_sigma fun _ => continuous_const
  have hc : IsClosed {p : A.D × A.D | A.edge p.1 p.2} :=
    (isClosed_eq (hi.comp continuous_snd) ((hi.comp continuous_fst).add continuous_const)).inter
      (A.closed_graph.preimage ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd)))
  rw [t2Space_iff_of_isOpenQuotientMap A.quotientMap]
  have eq : ∀ x y : A.D, A.q x = A.q y ↔ x = y ∨ A.edge x y ∨ A.edge y x :=
    fun x y => @Quotient.eq _ A.rel x y
  simp only [eq]
  exact isClosed_diagonal.union (hc.union (hc.preimage continuous_swap))

theorem sc [SecondCountableTopology P] : SecondCountableTopology A.M :=
  A.quotientMap.isQuotientMap.secondCountableTopology A.quotientMap.isOpenMap

end Pair
end
end MO406199.Collar

end

section

open OMA.S_mo_406199 Metric Topology
open scoped Manifold

namespace MO406199.Collar
noncomputable section

theorem connected_annulus : IsConnected annulus := by
  have hr : 1 < Module.rank ℝ E3 := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [E3]
  let f : ℝ × E3 → E3 := fun p => p.1 • p.2
  have he : f '' (Set.Ioo (1/2) 2 ×ˢ sphere 0 1) = annulus := by
    ext u
    constructor
    · rintro ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩
      change 1/2 < t ∧ t < 2 at ht
      change 1/2 < ‖t • x‖ ∧ ‖t • x‖ < 2
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t),
        mem_sphere_zero_iff_norm.mp hx, mul_one]
    intro hu
    have hp : 0 < ‖u‖ := lt_trans (by norm_num : (0:ℝ) < 1/2) hu.1
    refine ⟨(‖u‖, ‖u‖⁻¹ • u), ⟨hu, mem_sphere_zero_iff_norm.mpr ?_⟩, smul_inv_smul₀ hp.ne' u⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  rw [← he]
  exact ((isConnected_Ioo (by norm_num : (1:ℝ)/2 < 2)).prod
    (isConnected_sphere hr 0 zero_le_one)).image f
      (continuous_fst.smul continuous_snd).continuousOn

variable {P : Type} [TopologicalSpace P]

theorem remove_cap {s t b : Set P} (hs : IsPreconnected s) (ht : IsOpen t)
    (hb : IsOpen b) (he : s = t ∪ b) (hc : IsPreconnected (t ∩ b)) :
    IsPreconnected t := by
  subst s
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  have dis : Disjoint (t ∩ u) (t ∩ v) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.notMem_empty x (hd ▸ (show x ∈ t ∩ (u ∩ v) from ⟨hx.1,hx.2,hy.2⟩))
  have cov : t ⊆ (t ∩ u) ∪ (t ∩ v) := fun x hx =>
    (huv hx).imp (And.intro hx) (And.intro hx)
  rcases hc.subset_or_subset (ht.inter hu) (ht.inter hv) dis
      ((Set.inter_subset_left).trans cov) with h | h
  · have d : Disjoint ((t ∩ u) ∪ b) (t ∩ v) := by
      apply Disjoint.union_left dis
      exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp dis (h ⟨hy.1,hx⟩) hy
    rcases hs.subset_or_subset ((ht.inter hu).union hb) (ht.inter hv) d (by grind) with h' | h'
    · left; grind
    · right; grind
  · have d : Disjoint (t ∩ u) ((t ∩ v) ∪ b) := by
      apply Disjoint.union_right dis
      exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp dis hx (h ⟨hx.1,hy⟩)
    rcases hs.subset_or_subset (ht.inter hu) ((ht.inter hv).union hb) d (by grind) with h' | h'
    · left; grind
    · right; grind

namespace Port

variable (a : Port P)

theorem cap_patch : a.cap ⊆ patch a.e :=
  Set.image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))

theorem open_cap : IsOpen a.cap :=
  a.e.symm.isOpen_image_of_subset_source isOpen_ball fun _ h =>
    a.small (mem_ball_zero_iff.mp h).le

theorem remove [T2Space P] {s : Set P} (hs : IsPreconnected s) (ho : IsOpen s)
    (h : a.cap ⊆ s) : IsPreconnected (s \ a.hole) := by
  refine remove_cap hs (ho.sdiff a.closed_hole) a.open_cap ?_ ?_
  · have hh : a.hole ⊆ a.cap := Set.image_mono (closedBall_subset_ball (by norm_num))
    grind
  have he : (s \ a.hole) ∩ a.cap = a.e.symm '' annulus := by
    ext x
    constructor
    · rintro ⟨⟨_, hx⟩, u, hu, rfl⟩
      have hb := mem_ball_zero_iff.mp hu
      exact ⟨u, ⟨(a.off hb.le).mp hx, hb⟩, rfl⟩
    rintro ⟨u, hu, rfl⟩
    have hc : a.e.symm u ∈ a.cap := ⟨u, mem_ball_zero_iff.mpr hu.2, rfl⟩
    exact ⟨⟨h hc, (a.off hu.2.le).mpr hu.1⟩, hc⟩
  rw [he]
  exact connected_annulus.isPreconnected.image _
    (a.e.continuousOn_symm.mono fun _ hu => a.small hu.2.le)

end Port

namespace Pair

variable (A : Pair P)

theorem right_mem (i : ℕ) {u : E3} (hu : u ∈ annulus) :
    A.r.e.symm u ∈ A.region i :=
  ⟨(A.r.off hu.2.le).mpr hu.1, Or.inr fun h =>
    Set.disjoint_left.mp A.sep (A.l.hole_patch h) (A.r.mem_patch hu.2.le)⟩

theorem left_mem (i : ℕ) {u : E3} (hu : u ∈ annulus) :
    A.l.e.symm u ∈ A.region i :=
  ⟨fun h => Set.disjoint_left.mp A.sep (A.l.mem_patch hu.2.le) (A.r.hole_patch h),
    Or.inr ((A.l.off hu.2.le).mpr hu.1)⟩

instance inhabitedRegion (i : ℕ) : Nonempty (A.region i) :=
  let ⟨_, hu⟩ := connected_annulus.nonempty
  ⟨⟨_, A.right_mem i hu⟩⟩

theorem meets (i : ℕ) : (Set.range (A.put i) ∩ Set.range (A.put (i+1))).Nonempty := by
  obtain ⟨u, hu⟩ := connected_annulus.nonempty
  let x : A.region i := ⟨_, A.right_mem i hu⟩
  let y : A.region (i+1) := ⟨_, A.left_mem _ (flip_mem hu)⟩
  exact ⟨_, ⟨x,rfl⟩, y, ((A.eq_put _ _ x y).mpr (Or.inr (Or.inl ⟨rfl,u,hu,rfl,rfl⟩))).symm⟩

theorem covers (x : A.M) : ∃ i, x ∈ Set.range (A.put i) := by
  obtain ⟨⟨i, y⟩, rfl⟩ := Quotient.mk_surjective x
  exact ⟨i, y, rfl⟩

theorem pre [T2Space P] [PreconnectedSpace P] (i : ℕ) : IsPreconnected (A.region i) := by
  have h : IsPreconnected (A.region 0) := by
    have h := A.r.remove isPreconnected_univ isOpen_univ (Set.subset_univ _)
    simpa [region, Set.sdiff_eq, Set.compl_def] using h
  cases i with
  | zero => exact h
  | succ i =>
    have ht : A.l.cap ⊆ A.region 0 := fun _ hx =>
      ⟨fun hy => Set.disjoint_left.mp A.sep (A.l.cap_patch hx) (A.r.hole_patch hy), Or.inl rfl⟩
    simpa [region, Set.sdiff_eq, Set.compl_def, Set.inter_def] using A.l.remove h (A.opened _) ht

theorem connected [T2Space P] [PreconnectedSpace P] : ConnectedSpace A.M := by
  have hc (i : ℕ) : IsPreconnected (Set.range (A.put i)) := by
    have := isPreconnected_iff_preconnectedSpace.mp (A.pre i)
    exact isPreconnected_range (A.cont i)
  have h := IsPreconnected.iUnion_of_chain hc A.meets
  rw [Set.iUnion_eq_univ_iff.mpr A.covers] at h
  exact { isPreconnected_univ := h, toNonempty := ⟨A.put 0 (Classical.arbitrary _)⟩ }

end Pair
end
end MO406199.Collar

end

section

open OMA.S_mo_406199 Metric Topology
open scoped Manifold Topology

namespace MO406199.Collar
noncomputable section

variable {P : Type} [TopologicalSpace P] [T2Space P]

namespace Pair

variable (A : Pair P)

def view (i : ℕ) : OpenPartialHomeomorph A.M P :=
  ((A.emb i).toOpenPartialHomeomorph _).symm.trans
    ((A.opened i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)

theorem view_put (i : ℕ) (x : A.region i) : A.view i (A.put i x) = x.val :=
  congrArg Subtype.val ((A.emb i).toOpenPartialHomeomorph_left_inv _ (x := x))

theorem source (i : ℕ) : (A.view i).source = Set.range (A.put i) := by
  simp [view]

theorem target (i : ℕ) : (A.view i).target = A.region i := by
  simp [view]

theorem view_symm (i : ℕ) (x : A.region i) : (A.view i).symm x.val = A.put i x := by
  rw [← A.view_put i x, (A.view i).left_inv (by rw [A.source]; exact ⟨x,rfl⟩)]

theorem compare (i j : ℕ) {x : P} (hx : x ∈ (A.view i).target)
    (hy : (A.view i).symm x ∈ (A.view j).source) :
    let y := A.view j ((A.view i).symm x)
    (i = j ∧ x = y) ∨
    (j = i+1 ∧ ∃ u ∈ annulus, A.r.e.symm u = x ∧ A.l.e.symm (flipPoint u) = y) ∨
    (i = j+1 ∧ ∃ u ∈ annulus, A.l.e.symm u = x ∧ A.r.e.symm (flipPoint u) = y) := by
  let a : A.region i := ⟨x, by rwa [← A.target]⟩
  let b : A.region j := ⟨_, by rw [← A.target]; exact (A.view j).map_source hy⟩
  apply (A.eq_put i j a b).mp
  rw [← A.view_symm, ← A.view_symm]
  exact ((A.view j).left_inv hy).symm

variable [ChartedSpace E3 P]

abbrev charts : ChartedSpace E3 A.M where
  atlas := Set.range (fun d : A.D => (A.view d.1).trans (chartAt E3 (A.pt d)))
  chartAt x := let d := (A.quotientMap.surjective x).choose
               (A.view d.1).trans (chartAt E3 (A.pt d))
  mem_chart_source x := by
    let d := (A.quotientMap.surjective x).choose
    have hx : A.put d.1 d.2 = x := (A.quotientMap.surjective x).choose_spec
    change x ∈ (A.view d.1).source ∧ A.view d.1 x ∈ (chartAt E3 (A.pt d)).source
    rw [← hx, A.source, A.view_put]
    exact ⟨⟨_,rfl⟩, mem_chart_source E3 _⟩
  chart_mem_atlas _ := ⟨_, rfl⟩

end Pair

def Port.Smooth [ChartedSpace E3 P] (a : Port P) : Prop :=
  ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) a.e a.e.source ∧
  ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) a.e.symm a.e.target

variable [ChartedSpace E3 P]

omit [T2Space P] in
theorem Port.through {a b : Port P} (ha : a.Smooth) (hb : b.Smooth)
    (f : P → P) {x : P}
    (h : ∀ᶠ z in 𝓝 x, ∃ u ∈ annulus, a.e.symm u = z ∧ b.e.symm (flipPoint u) = f z) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) f x := by
  obtain ⟨u, hu, he, _⟩ := h.self_of_nhds
  have hx : x ∈ a.e.source := he ▸ a.e.map_target (a.small hu.2.le)
  have hf : a.e x ∈ annulus := by rw [← he, a.e.right_inv (a.small hu.2.le)]; exact hu
  have h₁ := ha.1.contMDiffAt (a.e.open_source.mem_nhds hx)
  have h₂ := (smooth_flip.contDiffAt (open_annulus.mem_nhds hf)).contMDiffAt
  have h₃ := hb.2.contMDiffAt (b.e.open_target.mem_nhds (b.small (flip_mem hf).2.le))
  apply (h₃.comp x (h₂.comp x h₁)).congr_of_eventuallyEq
  filter_upwards [h] with z hz
  obtain ⟨v,hv,rfl,he'⟩ := hz
  simp only [Function.comp_apply, a.e.right_inv (a.small hv.2.le), he']

namespace Pair

variable (A : Pair P) (hl : A.l.Smooth) (hr : A.r.Smooth)

include hl hr in
theorem switch (i j : ℕ) {x : P} (hx : x ∈ (A.view i).target)
    (hy : (A.view i).symm x ∈ (A.view j).source) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞))
      (A.view j ∘ (A.view i).symm) x := by
  have h := (A.view i).open_target.mem_nhds hx
  have k := (A.view i).continuousAt_symm hx ((A.view j).open_source.mem_nhds hy)
  rcases A.compare i j hx hy with ⟨rfl,_⟩ | ⟨he,_⟩ | ⟨he,_⟩
  · apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    exact (A.view i).right_inv hz
  · apply Port.through hr hl
    filter_upwards [h,k] with z hz hz'
    rcases A.compare i j hz hz' with h' | h' | h'
    · omega
    · exact h'.2
    · omega
  · apply Port.through hl hr
    filter_upwards [h,k] with z hz hz'
    rcases A.compare i j hz hz' with h' | h' | h'
    · omega
    · omega
    · exact h'.2

omit [T2Space P] in
set_option maxHeartbeats 600000 in
theorem via_views {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) P]
    (v : ℕ → OpenPartialHomeomorph M P)
    (hatlas : ∀ e ∈ atlas E3 M, ∃ i p, e = (v i).trans (chartAt E3 p))
    (hs : ∀ i j {x}, x ∈ (v i).target → (v i).symm x ∈ (v j).source →
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) (v j ∘ (v i).symm) x) :
    IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) M := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨i,p,rfl⟩ := hatlas a ha
  obtain ⟨j,q,rfl⟩ := hatlas b hb
  rintro z ⟨hz,_⟩
  let c := chartAt E3 p
  let d := chartAt E3 q
  let e := v i
  let f := v j
  change z ∈ (e.trans c).target ∧ (e.trans c).symm z ∈ (f.trans d).source at hz
  have hc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E3)) (x := p)).contMDiffAt
      (c.open_target.mem_nhds hz.1.1)
  have hd : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) d (f (e.symm (c.symm z))) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E3)) (x := q)).contMDiffAt
      (d.open_source.mem_nhds hz.2.2)
  have hm := hs i j (x := c.symm z) hz.1.2 hz.2.1
  exact (hd.comp z (hm.comp z hc)).contDiffAt.contDiffWithinAt

include hl hr in
theorem manifold [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) P] :
    letI := A.charts
    IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) A.M := by
  let := A.charts
  refine via_views A.view ?_ (A.switch hl hr)
  rintro _ ⟨d,rfl⟩
  exact ⟨d.1,A.pt d,rfl⟩

end Pair
end
end MO406199.Collar

end

section

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology

namespace MO406199
noncomputable section

def Acyclic (X : Type) [TopologicalSpace X] :=
  ∀ n : ℕ, 0 < n → Subsingleton (homology X n)

namespace Acyclic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev H (n : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

theorem of_retract (f : C(X,Y)) (g : C(Y,X))
    (h : ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id X)) (hy : Acyclic Y) :
    Acyclic X := by
  intro n hn
  let u := TopCat.ofHom f
  let v := TopCat.ofHom g
  obtain ⟨F⟩ := h
  have ht : TopCat.Homotopy (u ≫ v) (𝟙 (TopCat.of X)) := F
  have he : (H n).map (u ≫ v) = (H n).map (𝟙 (TopCat.of X)) :=
    ht.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at he
  have : Subsingleton ((H n).obj (TopCat.of Y)) := hy n hn
  constructor
  intro x y
  have eq : (H n).map u x = (H n).map u y := Subsingleton.elim _ _
  have eq' := congrArg ((H n).map v) eq
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, he] at eq'
  exact eq'

theorem of_homeomorph (e : X ≃ₜ Y) (hy : Acyclic Y) : Acyclic X :=
  of_retract _ _ e.toHomotopyEquiv.left_inv hy

theorem of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] : Acyclic X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  apply of_retract _ _ e.left_inv
  intro n hn
  apply (homology_vanish_iff Unit n).mpr
  exact singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hn.ne'

end Acyclic

/-- A comparison of two open covers in which one member is replaced.
The maps from the other member identify the same overlap. -/
def Comparison : Prop :=
  ∀ {X Y U W V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace W] [TopologicalSpace V]
    (a : U → X) (b : W → Y) (f : V → X) (g : V → Y),
    IsOpenEmbedding a → IsOpenEmbedding b → IsOpenEmbedding f → IsOpenEmbedding g →
    Set.range a ∪ Set.range f = Set.univ → Set.range b ∪ Set.range g = Set.univ →
    f ⁻¹' Set.range a = g ⁻¹' Set.range b →
    ContractibleSpace U → PathConnectedSpace W →
    Acyclic U → Acyclic W → Acyclic X → Acyclic Y

end
end MO406199

end

section

namespace MO406199.Cells

/-- Vertices are numbered from zero. Edges are oriented in increasing order
and listed lexicographically, starting with the four edges from vertex zero. -/
def edgeBoundary (x : Fin 10 → ℤ) : Fin 5 → ℤ :=
  ![-x 0 - x 1 - x 2 - x 3, x 0 - x 4 - x 5 - x 6,
    x 1 + x 4 - x 7 - x 8, x 2 + x 5 + x 7 - x 9, x 3 + x 6 + x 8 + x 9]

/-- The six oriented circuits are 01342, 42130, 40123, 02314, 01423, 21430. -/
def faceBoundary (y : Fin 6 → ℤ) : Fin 10 → ℤ :=
  ![y 0 + y 2 + y 4, -y 0 + y 3 + y 5, -y 1 - y 4 - y 5, y 1 - y 2 - y 3,
    -y 1 + y 2 - y 5, y 0 + y 1 - y 3, y 3 + y 4 + y 5, y 2 + y 3 + y 4,
    -y 0 - y 1 - y 4, y 0 + y 2 - y 5]

/-- Projection onto the six edges outside the spanning tree. -/
def chords (x : Fin 10 → ℤ) : Fin 6 → ℤ := ![x 4,x 5,x 6,x 7,x 8,x 9]

def solve (w : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![w 2 - w 3 + w 5, -w 0 - w 2 + w 3, w 1 + w 3 + w 4,
    -w 0 - w 1 + w 5, w 0 - w 4 - w 5, w 1 + w 2 + w 4]

theorem left_inverse (y : Fin 6 → ℤ) : solve (chords (faceBoundary y)) = y := by
  funext i
  fin_cases i <;> simp [solve, chords, faceBoundary] <;> ring

theorem right_inverse (w : Fin 6 → ℤ) : chords (faceBoundary (solve w)) = w := by
  funext i
  fin_cases i <;> simp [solve, chords, faceBoundary] <;> ring

theorem face_injective : Function.Injective faceBoundary :=
  Function.LeftInverse.injective (g := solve ∘ chords) left_inverse

theorem boundary_squared (y : Fin 6 → ℤ) : edgeBoundary (faceBoundary y) = 0 := by
  funext i
  fin_cases i <;> simp [edgeBoundary, faceBoundary] <;> ring

theorem fill (x : Fin 10 → ℤ) (hx : edgeBoundary x = 0) :
    faceBoundary (solve (chords x)) = x := by
  have h₁ := congrFun hx 1
  have h₂ := congrFun hx 2
  have h₃ := congrFun hx 3
  have h₄ := congrFun hx 4
  simp [edgeBoundary] at h₁ h₂ h₃ h₄
  funext i
  fin_cases i <;> simp [faceBoundary, solve, chords] <;> omega

theorem exact_edges (x : Fin 10 → ℤ) :
    edgeBoundary x = 0 ↔ ∃ y, faceBoundary y = x := by
  refine ⟨fun hx => ⟨_, fill x hx⟩, ?_⟩
  rintro ⟨y,rfl⟩
  exact boundary_squared y

theorem exact_vertices (z : Fin 5 → ℤ) :
    z 0 + z 1 + z 2 + z 3 + z 4 = 0 ↔ ∃ x, edgeBoundary x = z := by
  constructor
  · intro hz
    refine ⟨![z 1,z 2,z 3,z 4,0,0,0,0,0,0], ?_⟩
    funext i
    fin_cases i <;> simp [edgeBoundary]
    omega
  rintro ⟨x,rfl⟩
  simp [edgeBoundary]
  ring

end MO406199.Cells

end

end

section

section

open OMA.S_mo_406199 Metric Topology
open scoped Manifold Topology

namespace MO406199.Collar
noncomputable section

variable {P : Type} [TopologicalSpace P] [ChartedSpace E3 P]
  [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) P]

theorem port_at (p : P) {s : Set P} (hs : s ∈ 𝓝 p) :
    ∃ a : Port P, a.Smooth ∧ a.e.symm 0 = p ∧ patch a.e ⊆ s := by
  let c := chartAt E3 p
  have hp : p ∈ c.source := mem_chart_source _ _
  have ht := c.map_source hp
  have hn : c.target ∩ c.symm ⁻¹' s ∈ 𝓝 (c p) :=
    Filter.inter_mem (c.open_target.mem_nhds ht)
      (c.continuousAt_symm ht (by rwa [c.left_inv hp]))
  obtain ⟨d,hd,hb⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let r := d / 3
  have hr : 0 < r := by unfold r; positivity
  let g : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft (c p))
  have hg (x : E3) : g x = c p + r • x := rfl
  have hsub : Set.MapsTo g (closedBall 0 3) (c.target ∩ c.symm ⁻¹' s) := by
    intro x hx
    apply hb
    rw [mem_closedBall, dist_eq_norm, hg, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    calc
      _ ≤ r * 3 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hr.le
      _ = d := by unfold r; ring
  let a : Port P := ⟨c.transHomeomorph g.symm, fun _ hx => (hsub hx).1⟩
  refine ⟨a, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h : ContDiff ℝ (↑(⊤ : ℕ∞)) g.symm := by
      change ContDiff ℝ _ (fun x => r⁻¹ • (-(c p) + x))
      fun_prop
    exact h.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := p))
  · have h : ContDiff ℝ (↑(⊤ : ℕ∞)) g := by
      change ContDiff ℝ _ (fun x => c p + r • x)
      fun_prop
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E3)) (x := p)).comp h.contMDiff.contMDiffOn
      (fun _ hx => hx)
  · change c.symm (g 0) = p
    rw [hg, smul_zero, add_zero, c.left_inv hp]
  · rintro _ ⟨x,hx,rfl⟩
    exact (hsub hx).2

theorem other_point (p : P) : ∃ q : P, q ≠ p := by
  obtain ⟨a,_,he,_⟩ := port_at p (s := Set.univ) Filter.univ_mem
  obtain ⟨u,hu⟩ := connected_annulus.nonempty
  refine ⟨a.e.symm u, fun h => ?_⟩
  have hz := a.e.symm.injOn (a.small hu.2.le) (a.small (by simp : ‖(0:E3)‖ ≤ 2))
    (h.trans he.symm)
  have h₁ := hu.1
  rw [hz,norm_zero] at h₁
  norm_num at h₁

end
end MO406199.Collar

namespace MO406199.Icosa
open Collar

variable [ChartedSpace E3 P] [IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) P]

theorem ports_avoiding :
    ∃ A : Pair P, A.l.Smooth ∧ A.r.Smooth ∧ A.r.e.symm 0 = projection 1 ∧
    ∃ x : S, ∃ γ : Path x (a * x), ∃ β : Path (projection x) (projection x),
      (∀ t, projection (γ t) = β t) ∧ (∀ t, β t ∉ patch A.l.e) ∧
      ∀ t, β t ∉ patch A.r.e := by
  let p := projection 1
  obtain ⟨q,hq⟩ := other_point p
  obtain ⟨x,γ,β,hγ,hβ,_⟩ := avoiding_loop ((Set.finite_singleton p).insert q)
  obtain ⟨u,v,hu,hv,hqu,hpv,hd⟩ := t2_separation hq
  have hc := (isCompact_range β.continuous).isClosed.isOpen_compl
  have h₁ : q ∉ Set.range β := by
    rintro ⟨t,rfl⟩
    exact hβ t (Set.mem_insert _ _)
  have h₂ : p ∉ Set.range β := by
    rintro ⟨t,he⟩
    exact hβ t (Or.inr he)
  obtain ⟨l,hl,_,hlu⟩ := port_at q ((hu.inter hc).mem_nhds ⟨hqu,h₁⟩)
  obtain ⟨r,hr,he,hrv⟩ := port_at p ((hv.inter hc).mem_nhds ⟨hpv,h₂⟩)
  let A : Pair P := ⟨l,r,hd.mono (hlu.trans Set.inter_subset_left)
    (hrv.trans Set.inter_subset_left)⟩
  exact ⟨A,hl,hr,he,x,γ,β,hγ,fun t h => (hlu h).2 ⟨t,rfl⟩,
    fun t h => (hrv h).2 ⟨t,rfl⟩⟩

end MO406199.Icosa

end

section

open OMA.S_mo_406199 Topology
open scoped Manifold Topology

namespace MO406199.Collar.Pair
noncomputable section

variable {P : Type} [TopologicalSpace P] [T2Space P] (A : Pair P)

def collapse (i : ℕ) : C(P,P) :=
  if i = 0 then ⟨pinch A.r.e, pinch_continuous A.r.e A.r.full⟩
  else doublePinch A.l.e A.r.e A.l.full A.r.full

def localCollapse (i : ℕ) : C(Set.range (A.put i), P) :=
  (A.collapse i).comp ⟨fun x => A.view i x, continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (A.view i) (Set.range (A.put i)) by
      rw [← A.source]; exact (A.view i).continuousOn)⟩

theorem on_put (i : ℕ) (x : A.region i) :
    A.localCollapse i ⟨A.put i x, ⟨x,rfl⟩⟩ = A.collapse i x.val := by
  change A.collapse i (A.view i (A.put i x)) = _
  rw [A.view_put]

theorem on_right (i : ℕ) {u : E3} (hu : u ∈ annulus) :
    A.collapse i (A.r.e.symm u) = A.r.e.symm 0 := by
  unfold collapse
  split
  · exact pinch_annulus A.r.e A.r.full hu
  exact double_right _ _ A.l.full A.r.full A.sep hu

def pieces : Pieces A.M P where
  U i := Set.range (A.put i)
  opened i := (A.emb i).isOpen_range
  cover := A.covers
  left := pinch A.r.e (A.l.e.symm 0)
  right := A.r.e.symm 0
  localMap := A.localCollapse
  overlap := by
    rintro i j hij _ ⟨x,rfl⟩ ⟨y,hy⟩
    rcases (A.eq_put i j x y).mp hy.symm with h | ⟨hj,u,hu,hr,hl⟩ | h
    · omega
    · refine ⟨hj, ?_, ?_⟩
      · rw [A.on_put, ← hr]
        exact A.on_right i hu
      · have he : (⟨A.put i x, ⟨y,hy⟩⟩ : Set.range (A.put j)) = ⟨A.put j y, ⟨y,rfl⟩⟩ :=
          Subtype.ext hy.symm
        rw [he, A.on_put, ← hl, collapse, if_neg (by omega : j ≠ 0)]
        exact double_left _ _ A.l.full A.r.full (flip_mem hu)
    · omega

theorem outside (i : ℕ) {x : P} (hl : x ∉ patch A.l.e) (hr : x ∉ patch A.r.e) :
    A.collapse i x = x := by
  unfold collapse
  split
  · exact pinch_outside _ hr
  exact double_outside _ _ A.l.full A.r.full hl hr

def into (i : ℕ) : C(A.region i, A.pieces.U i) :=
  ⟨fun x => ⟨A.put i x, ⟨x,rfl⟩⟩, (A.cont i).subtype_mk _⟩

theorem carry {x : P} (β : Path x x) (hl : ∀ t, β t ∉ patch A.l.e)
    (hr : ∀ t, β t ∉ patch A.r.e) (i : ℕ) :
    ∃ y : A.pieces.U i, ∃ δ : Path y y, ∀ t, A.pieces.localMap i (δ t) = β t := by
  have h (t) : β t ∈ A.region i :=
    ⟨fun h => hr t (A.r.hole_patch h), Or.inr fun h => hl t (A.l.hole_patch h)⟩
  let z : A.region i := ⟨x, β.source ▸ h 0⟩
  let γ : Path z z :=
    ⟨⟨fun t => ⟨β t, h t⟩, β.continuous.subtype_mk _⟩, Subtype.ext β.source, Subtype.ext β.target⟩
  refine ⟨_, γ.map (A.into i).continuous, fun t => ?_⟩
  exact (A.on_put i (γ t)).trans (A.outside i (hl t) (hr t))

end
end MO406199.Collar.Pair

namespace MO406199.Icosa

open Collar

theorem reduction
    (vanish : ∀ A : Pair P, A.r.e.symm 0 = projection 1 →
      ∀ i n : ℕ, 0 < n → Subsingleton (homology (A.pieces.stages.U i) n)) :
    type_of% @OMA.S_mo_406199.main := by
  obtain ⟨atlas,hsm⟩ := smooth_P
  let : ChartedSpace E3 P := atlas
  let : IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) P := hsm
  obtain ⟨A,hl,hr,he,x,γ,β,hγ,h₁,h₂⟩ := ports_avoiding
  let := countable_topology
  let := path_quotient
  let := A.charts
  let : IsManifold 𝓘(ℝ, E3) (↑(⊤ : ℕ∞)) A.M := A.manifold hl hr
  let := A.haus
  let := A.sc
  let := A.connected
  let : LocallyPathConnectedSpace A.M := ChartedSpace.locallyPathConnectedSpace E3 A.M
  have : PathConnectedSpace A.M := pathConnectedSpace_iff_connectedSpace.mpr A.connected
  apply Pieces.assemble_pieces A.pieces _ (vanish A he)
  intro i
  obtain ⟨y,δ,hδ⟩ := A.carry β h₁ h₂ i
  have hne : x ≠ a * x := fun h => a_ne_one (mul_right_cancel (h.symm.trans (one_mul x).symm))
  exact ⟨y,δ,x,a*x,γ,hne,fun t => (hγ t).trans (hδ t).symm⟩

end MO406199.Icosa

end

end

section

section

open OMA.S_mo_406199 CategoryTheory Topology

namespace MO406199.MV
noncomputable section

abbrev Complex := ChainComplex (ModuleCat.{0} ℤ) ℕ

variable {X Y U W V : Complex}

def Small (a : U ⟶ X) (f : V ⟶ X) (n : ℕ) (z : X.X n) :=
  ∃ u v, z = a.f n u + f.f n v

def Subdivision (a : U ⟶ X) (f : V ⟶ X) :=
  ∀ n (z : X.X (n+1)), Small a f n (X.d (n+1) n z) →
    ∃ t, Small a f (n+1) (z - X.d (n+2) (n+1) t)

def Support (a : U ⟶ X) (f : V ⟶ X) (b : W ⟶ Y) (g : V ⟶ Y) :=
  ∀ n (v : V.X n), (∃ u, f.f n v = a.f n u) ↔ (∃ w, g.f n v = b.f n w)

theorem move (f : V ⟶ X) (n m : ℕ) (v : V.X n) :
    X.d n m (f.f n v) = f.f m (V.d n m v) := by
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]

theorem dd (X : Complex) (n m k : ℕ) (v : X.X n) :
    X.d m k (X.d n m v) = 0 := by
  rw [← ModuleCat.comp_apply, X.d_comp_d]
  rfl

theorem fill_iff (X : Complex) (n : ℕ) :
    X.ExactAt (n+1) ↔ ∀ z : X.X (n+1), X.d (n+1) n z = 0 →
      ∃ t, X.d (n+2) (n+1) t = z := by
  rw [X.exactAt_iff' (n+2) (n+1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  rfl

/-- A homotopy retraction lets a bounding chain be replaced by one in the subspace. -/
theorem retract_fill (a : U ⟶ X) (r : X ⟶ U) (h : Homotopy (𝟙 U) (a ≫ r))
    [Mono a] (n : ℕ) (z : U.X n) (t : X.X (n+1)) (ht : X.d (n+1) n t = a.f n z) :
    ∃ u, U.d (n+1) n u = z := by
  have hz : U.d n (n-1) z = 0 := by
    apply (ModuleCat.mono_iff_injective (a.f (n-1))).mp inferInstance
    rw [map_zero, ← move, ← ht, dd]
  have he := h.comm n
  rw [dNext_nat, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)] at he
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) z
  change z = h.hom (n-1) n (U.d n (n-1) z) + U.d (n+1) n (h.hom n (n+1) z) +
    r.f n (a.f n z) at eq
  rw [hz, map_zero, zero_add] at eq
  refine ⟨h.hom n (n+1) z + r.f (n+1) t, ?_⟩
  rw [map_add, move, ht, ← eq]

theorem relative_fill (a : U ⟶ X) (f : V ⟶ X) (r : X ⟶ U)
    (h : Homotopy (𝟙 U) (a ≫ r)) [Mono a] (sd : Subdivision a f) (n : ℕ)
    (hx : X.ExactAt (n+1)) (v : V.X (n+1)) (u : U.X n)
    (hu : f.f n (V.d (n+1) n v) = a.f n u) :
    ∃ t w, f.f (n+1) (v - V.d (n+2) (n+1) t) = a.f (n+1) w := by
  obtain ⟨p,hp⟩ := retract_fill a r h n u (f.f (n+1) v) ((move _ _ _ _).trans hu)
  have hz : X.d (n+1) n (f.f (n+1) v - a.f (n+1) p) = 0 := by
    rw [map_sub, move, move, hp, hu, sub_self]
  obtain ⟨t,ht⟩ := (fill_iff X n).mp hx _ hz
  obtain ⟨s,q,y,hs⟩ := sd (n+1) t ⟨-p,v,by rw [ht, map_neg]; abel⟩
  have he := congrArg (X.d (n+2) (n+1)) hs
  rw [map_sub, dd, sub_zero, ht, map_add, move, move] at he
  refine ⟨y,p + U.d (n+2) (n+1) q,?_⟩
  rw [map_sub,map_add]
  rw [sub_eq_iff_eq_add.mp he]
  abel

theorem comparison (a : U ⟶ X) (f : V ⟶ X) (b : W ⟶ Y) (g : V ⟶ Y)
    (r : X ⟶ U) (h : Homotopy (𝟙 U) (a ≫ r)) [Mono a] [Mono b]
    (sx : Subdivision a f) (sy : Subdivision b g) (s : Support a f b g)
    (n : ℕ) (hx : X.ExactAt (n+1)) (hw : W.ExactAt (n+1)) :
    Y.ExactAt (n+1) := by
  rw [fill_iff]
  intro z hz
  obtain ⟨t,w,v,he⟩ := sy n z ⟨0,0,by rw [hz, map_zero, map_zero, zero_add]⟩
  have hk := congrArg (Y.d (n+1) n) he
  rw [map_sub, dd, hz, sub_zero, map_add, move, move] at hk
  obtain ⟨u,hu⟩ := (s n (V.d (n+1) n v)).mpr
    ⟨-W.d (n+1) n w, by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hk.symm⟩
  obtain ⟨l,p,hp⟩ := relative_fill a f r h sx n hx v u hu
  obtain ⟨q,hq⟩ := (s _ _).mp ⟨p,hp⟩
  have hj : z - Y.d (n+2) (n+1) (t + g.f (n+2) l) = b.f (n+1) (w + q) := by
    rw [map_add, move, ← sub_sub, he, map_add, ← hq, map_sub]
    abel
  have hc : W.d (n+1) n (w+q) = 0 := by
    apply (ModuleCat.mono_iff_injective (b.f n)).mp inferInstance
    rw [map_zero, ← move, ← hj, map_sub, dd, hz, sub_zero]
  obtain ⟨k,hk⟩ := (fill_iff W n).mp hw _ hc
  refine ⟨b.f (n+2) k + (t + g.f (n+2) l), ?_⟩
  rw [map_add, move, hk, ← hj, sub_add_cancel]

end
end MO406199.MV

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology
open scoped Simplicial

namespace MO406199.MV
noncomputable section

abbrev R := ModuleCat.of ℤ ℤ
abbrev Sx (X : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌
abbrev simplex {V X : TopCat.{0}} (f : V ⟶ X) (n : ℕ) :=
  (TopCat.toSSet.map f).app (.op ⦋n⦌)

variable {X Y U W V : TopCat.{0}}

theorem supported (a : U ⟶ X) (ha : IsOpenEmbedding a) (n : ℕ) (x : Sx X n) :
    x ∈ Set.range (simplex a n) ↔
      ∀ t, X.toSSetObjEquiv (.op ⦋n⦌) x t ∈ Set.range a := by
  constructor
  · rintro ⟨y,rfl⟩ t
    exact ⟨U.toSSetObjEquiv (.op ⦋n⦌) y t,rfl⟩
  intro h
  let e := ha.isEmbedding.toHomeomorph
  let σ := X.toSSetObjEquiv (.op ⦋n⦌) x
  refine ⟨(U.toSSetObjEquiv (.op ⦋n⦌)).symm
    ⟨fun t => e.symm ⟨σ t,h t⟩, e.symm.continuous.comp (σ.continuous.subtype_mk _)⟩, ?_⟩
  apply (X.toSSetObjEquiv (.op ⦋n⦌)).injective
  ext t
  exact congrArg Subtype.val (e.apply_symm_apply ⟨σ t,h t⟩)

theorem transfer (a : U ⟶ X) (f : V ⟶ X) (b : W ⟶ Y) (g : V ⟶ Y)
    [Mono f] (n : ℕ) (h : ∀ v, simplex f n v ∈ Set.range (simplex a n) →
      simplex g n v ∈ Set.range (simplex b n)) (v : (chains.obj V).X n)
    (hv : ∃ u, (chains.map f).f n v = (chains.map a).f n u) :
    ∃ w, (chains.map g).f n v = (chains.map b).f n w := by
  classical
  let B := LinearMap.range ((chains.map b).f n).hom
  let : Module ℤ ((chains.obj Y).X n ⧸ B) := Submodule.Quotient.module B
  let Z := ModuleCat.of ℤ ((chains.obj Y).X n ⧸ B)
  let q : (chains.obj Y).X n ⟶ Z := ModuleCat.ofHom B.mkQ
  have hq : (chains.map b).f n ≫ q = 0 := by
    ext w
    change Submodule.Quotient.mk ((chains.map b).f n w) = (0 : (chains.obj Y).X n ⧸ B)
    exact (Submodule.Quotient.mk_eq_zero B).mpr ⟨w,rfl⟩
  let d : Sx X n → (R ⟶ Z) := fun x =>
    if hx : x ∈ Set.range (simplex f n) then
      (TopCat.toSSet.obj Y).ιChainComplex (simplex g n hx.choose) ≫ q
    else 0
  let p : (chains.obj X).X n ⟶ Z := Limits.Sigma.desc d
  have hp (x : Sx X n) : (TopCat.toSSet.obj X).ιChainComplex x ≫ p = d x :=
    Limits.Sigma.ι_desc _ _
  have hf : Function.Injective (simplex f n) :=
    (mono_iff_injective _).mp inferInstance
  have hd (x : Sx V n) : d (simplex f n x) =
      (TopCat.toSSet.obj Y).ιChainComplex (simplex g n x) ≫ q := by
    have hx : simplex f n x ∈ Set.range (simplex f n) := ⟨x,rfl⟩
    simp only [d, dif_pos hx, hf hx.choose_spec]
  have h₁ : (chains.map a).f n ≫ p = 0 := by
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj U) (R := R) (n := n)
    intro u
    erw [← Category.assoc]
    erw [SSet.ι_chainComplexMap_f, hp, Limits.comp_zero]
    by_cases hx : simplex a n u ∈ Set.range (simplex f n)
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨w,hw⟩ := h x ⟨u,hx.symm⟩
      change d (simplex a n u) = _
      rw [← hx, hd, ← hw]
      erw [← SSet.ι_chainComplexMap_f, Category.assoc, hq, Limits.comp_zero]
    exact dif_neg hx
  have h₂ : (chains.map f).f n ≫ p = (chains.map g).f n ≫ q := by
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj V) (R := R) (n := n)
    intro x
    erw [← Category.assoc, ← Category.assoc]
    erw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, hp]
    exact hd x
  obtain ⟨u,hu⟩ := hv
  suffices q ((chains.map g).f n v) = 0 by
    change Submodule.Quotient.mk ((chains.map g).f n v) = (0 : (chains.obj Y).X n ⧸ B) at this
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero B).mp this
    exact ⟨w,hw.symm⟩
  rw [← ModuleCat.comp_apply, ← h₂, ModuleCat.comp_apply, hu,
    ← ModuleCat.comp_apply, h₁]
  rfl

end
end MO406199.MV

namespace MO406199.MV
noncomputable section

def SmallChains : Prop :=
  ∀ {X U V : TopCat.{0}} (a : U ⟶ X) (f : V ⟶ X),
    IsOpenEmbedding a → IsOpenEmbedding f → Set.range a ∪ Set.range f = Set.univ →
    Subdivision (chains.map a) (chains.map f)

theorem specialize (sd : SmallChains) : Comparison := by
  intro X Y U W V _ _ _ _ _ a b f g ha hb hf hg hx hy he hc _ _ hw hz
  let A := TopCat.ofHom (⟨a,ha.continuous⟩ : C(U,X))
  let B := TopCat.ofHom (⟨b,hb.continuous⟩ : C(W,Y))
  let F := TopCat.ofHom (⟨f,hf.continuous⟩ : C(V,X))
  let G := TopCat.ofHom (⟨g,hg.continuous⟩ : C(V,Y))
  have : Mono A := (TopCat.mono_iff_injective _).mpr ha.injective
  have : Mono B := (TopCat.mono_iff_injective _).mpr hb.injective
  have : Mono F := (TopCat.mono_iff_injective _).mpr hf.injective
  have : Mono G := (TopCat.mono_iff_injective _).mpr hg.injective
  have hs : Support (chains.map A) (chains.map F) (chains.map B) (chains.map G) := by
    intro n v
    have h (x : Sx (TopCat.of V) n) :
        simplex F n x ∈ Set.range (simplex A n) ↔ simplex G n x ∈ Set.range (simplex B n) := by
      rw [supported A ha, supported B hb]
      exact forall_congr' fun t => Set.ext_iff.mp he ((TopCat.of V).toSSetObjEquiv (.op ⦋n⦌) x t)
    exact ⟨transfer A F B G n (fun x => (h x).mp) v,transfer B G A F n (fun x => (h x).mpr) v⟩
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic U
  let r := TopCat.ofHom (ContinuousMap.const X p)
  have ht : TopCat.Homotopy (𝟙 (TopCat.of U)) (A ≫ r) := H
  have hr := ht.singularChainComplexFunctorObjMap R
  rw [CategoryTheory.Functor.map_id, Functor.map_comp] at hr
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [homology_vanish_iff]
    exact comparison (chains.map A) (chains.map F) (chains.map B) (chains.map G)
      (chains.map r) hr (sd A F ha hf hx) (sd B G hb hg hy) hs n
      ((homology_vanish_iff _ _).mp (hz _ hn)) ((homology_vanish_iff _ _).mp (hw _ hn))

end
end MO406199.MV

end

end

section

open OMA.S_mo_406199 Metric Topology
open scoped Manifold Topology

namespace MO406199.Collar.Pair
noncomputable section

variable {P : Type} [TopologicalSpace P] [T2Space P] (A : Pair P)

abbrev stage (i : ℕ) := A.pieces.stages.U i
abbrev B := ball (0 : E3) 2

def capIn (u : B) : A.region 0 :=
  ⟨A.l.e.symm u, fun h => Set.disjoint_left.mp A.sep
    (A.l.mem_patch (mem_ball_zero_iff.mp u.property).le) (A.r.hole_patch h), Or.inl rfl⟩

def inc (i : ℕ) (x : A.region (i+1)) : A.region 0 := ⟨x.val,x.property.1,Or.inl rfl⟩

def prev (i : ℕ) := Set.inclusion (A.pieces.stages.mono (Nat.le_succ i))

def last (i : ℕ) (x : A.region (i+1)) : A.stage (i+1) :=
  ⟨A.put (i+1) x, Set.mem_iUnion₂.mpr ⟨i+1,le_rfl,x,rfl⟩⟩

theorem cap_emb : IsOpenEmbedding A.capIn := by
  apply (IsOpenEmbedding.of_comp_iff _ (A.opened 0).isOpenEmbedding_subtypeVal).mp
  let f : B → A.l.e.symm.source := fun x => ⟨x.val,A.l.small (mem_ball_zero_iff.mp x.property).le⟩
  have hf : IsOpenEmbedding f :=
    (IsOpenEmbedding.of_comp_iff _ A.l.e.symm.open_source.isOpenEmbedding_subtypeVal).mp
      isOpen_ball.isOpenEmbedding_subtypeVal
  exact A.l.e.symm.isOpenEmbedding_restrict.comp hf

theorem inc_emb (i : ℕ) : IsOpenEmbedding (A.inc i) :=
  (IsOpenEmbedding.of_comp_iff _ (A.opened 0).isOpenEmbedding_subtypeVal).mp
    (A.opened (i+1)).isOpenEmbedding_subtypeVal

theorem prev_emb (i : ℕ) : IsOpenEmbedding (A.prev i) :=
  (IsOpenEmbedding.of_comp_iff _ (A.pieces.stages.isOpen (i+1)).isOpenEmbedding_subtypeVal).mp
    (A.pieces.stages.isOpen i).isOpenEmbedding_subtypeVal

theorem last_emb (i : ℕ) : IsOpenEmbedding (A.last i) :=
  (IsOpenEmbedding.of_comp_iff _ (A.pieces.stages.isOpen (i+1)).isOpenEmbedding_subtypeVal).mp
    (A.emb (i+1))

omit [T2Space P] in
theorem fill_cover (i : ℕ) : Set.range A.capIn ∪ Set.range (A.inc i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x.val ∈ A.l.hole
  · obtain ⟨u,hu,he⟩ := h
    exact Or.inl ⟨⟨u,closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 2) hu⟩, Subtype.ext he⟩
  exact Or.inr ⟨⟨x.val,x.property.1,Or.inr h⟩,rfl⟩

theorem stage_cover (i : ℕ) : Set.range (A.prev i) ∪ Set.range (A.last i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp x.property
  rcases Nat.eq_or_lt_of_le hj with rfl | h
  · obtain ⟨y,hy⟩ := hx
    exact Or.inr ⟨y,Subtype.ext hy⟩
  exact Or.inl ⟨⟨x.val, Set.mem_iUnion₂.mpr ⟨j,Nat.le_of_lt_succ h,hx⟩⟩, rfl⟩

theorem overlap (i : ℕ) : A.inc i ⁻¹' Set.range A.capIn =
    A.last i ⁻¹' Set.range (A.prev i) := by
  ext x
  constructor
  · rintro ⟨u,hu⟩
    have he : A.l.e.symm u.val = x.val := congrArg Subtype.val hu
    have h₂ := mem_ball_zero_iff.mp u.property
    have h₁ : A.l.e.symm u.val ∉ A.l.hole := by
      rw [he]
      exact x.property.2.resolve_left (Nat.succ_ne_zero _)
    have h : u.val ∈ annulus := ⟨(A.l.off h₂.le).mp h₁,h₂⟩
    let y : A.region i := ⟨_,A.right_mem i (flip_mem h)⟩
    have hy : A.put i y = A.put (i+1) x := by
      apply (A.eq_put _ _ _ _).mpr
      exact Or.inr (Or.inl ⟨rfl,_,flip_mem h,rfl,by rw [flip_twice]; exact he⟩)
    exact ⟨⟨_,Set.mem_iUnion₂.mpr ⟨i,le_rfl,y,rfl⟩⟩,Subtype.ext hy⟩
  rintro ⟨y,hy⟩
  obtain ⟨j,hj,z,hz⟩ := Set.mem_iUnion₂.mp y.property
  have he : A.put j z = A.put (i+1) x := hz.trans (congrArg Subtype.val hy)
  rcases (A.eq_put _ _ _ _).mp he with h | ⟨_,u,hu,_,hl⟩ | h
  · omega
  · exact ⟨⟨_,mem_ball_zero_iff.mpr (flip_mem hu).2⟩,Subtype.ext hl⟩
  · omega

theorem stage_zero : A.stage 0 = Set.range (A.put 0) := by
  change (⋃ i ≤ 0, Set.range (A.put i)) = _
  simp

theorem stage_path [PreconnectedSpace P] [LocallyPathConnectedSpace A.M] (i : ℕ) :
    PathConnectedSpace (A.stage i) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply (A.pieces.stages.isOpen i).isConnected_iff_isPathConnected.mp
  apply IsConnected.biUnion_of_chain (t := Set.Iic i) Set.nonempty_Iic Set.ordConnected_Iic
  · intro j _
    have := isPreconnected_iff_preconnectedSpace.mp (A.pre j)
    exact ⟨Set.range_nonempty _, isPreconnected_range (A.cont j)⟩
  exact fun j _ _ => A.meets j

theorem inductive_vanishing [PreconnectedSpace P] [LocallyPathConnectedSpace A.M]
    (cmp : Comparison) (base : Acyclic (A.region 0)) (i : ℕ) : Acyclic (A.stage i) := by
  induction i with
  | zero =>
    rw [A.stage_zero]
    exact Acyclic.of_homeomorph (A.emb 0).isEmbedding.toHomeomorph.symm base
  | succ i ih =>
    have : ContractibleSpace B := Metric.contractibleSpace_ball (by norm_num)
    exact cmp A.capIn (A.prev i) (A.inc i) (A.last i)
      A.cap_emb (A.prev_emb i) (A.inc_emb i) (A.last_emb i)
      (A.fill_cover i) (A.stage_cover i) (A.overlap i)
      inferInstance (A.stage_path i) (Acyclic.of_contractible B) ih base

end
end MO406199.Collar.Pair

namespace MO406199.Icosa

open Collar

theorem assemble_chain (cmp : Comparison)
    (base : ∀ r : Port P, r.e.symm 0 = projection 1 → Acyclic (r.holeᶜ : Set P)) :
    type_of% @OMA.S_mo_406199.main := by
  apply reduction
  intro A he
  have := path_quotient
  obtain ⟨c, _⟩ := smooth_P
  let : ChartedSpace E3 P := c
  let := A.charts
  have : LocallyPathConnectedSpace A.M := ChartedSpace.locallyPathConnectedSpace E3 A.M
  have h₀ : Acyclic (A.region 0) := by
    have heq : A.region 0 = A.r.holeᶜ := by ext x; simp [Pair.region]
    rw [heq]
    exact base A.r he
  exact A.inductive_vanishing cmp h₀

end MO406199.Icosa

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV
noncomputable section

variable {X U V : Complex} {a : U ⟶ X} {f : V ⟶ X}

theorem Small.add {n : ℕ} {z y : X.X n} (hz : Small a f n z) (hy : Small a f n y) :
    Small a f n (z + y) := by
  obtain ⟨u,v,rfl⟩ := hz
  obtain ⟨w,t,rfl⟩ := hy
  exact ⟨u+w,v+t,by rw [map_add,map_add]; abel⟩

theorem Small.scale {n : ℕ} {z : X.X n} (hz : Small a f n z) (c : ℤ) :
    Small a f n (c • z) := by
  obtain ⟨u,v,rfl⟩ := hz
  exact ⟨c • u,c • v,by rw [map_zsmul,map_zsmul,zsmul_add]⟩

def eventual (a : U ⟶ X) (f : V ⟶ X) (s : X ⟶ X) (n : ℕ) : Submodule ℤ (X.X n) where
  carrier := {z | ∀ᶠ k : ℕ in atTop, Small a f n ((s.f n)^[k] z)}
  zero_mem' := by
    apply Eventually.of_forall
    intro k
    rw [Function.iterate_fixed (show s.f n 0 = 0 by rw [map_zero]) k]
    exact ⟨0,0,by rw [map_zero,map_zero,zero_add]⟩
  add_mem' := by
    intro z y hz hy
    filter_upwards [hz,hy] with k h₁ h₂
    have h : (s.f n)^[k] (z + y) = (s.f n)^[k] z + (s.f n)^[k] y := by
      clear h₁ h₂
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_add,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    erw [h]
    exact h₁.add h₂
  smul_mem' := by
    intro c z hz
    filter_upwards [hz] with k h₁
    have h : (s.f n)^[k] (c • z) = c • (s.f n)^[k] z := by
      clear h₁
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zsmul,
          Function.iterate_succ_apply']
    have hc := @Int.cast_smul_eq_zsmul ℤ _ _ _ (X.X n).isModule c z
    rw [Int.cast_id] at hc
    rw [hc]
    erw [h]
    exact h₁.scale c

theorem eventually_all {Y : TopCat.{0}} (n : ℕ)
    (B : Submodule ℤ ((chains.obj Y).X n))
    (h : ∀ (x : Sx Y n) (c : R), (TopCat.toSSet.obj Y).ιChainComplex (R := R) x c ∈ B)
    (z : (chains.obj Y).X n) : z ∈ B := by
  let : Module ℤ ((chains.obj Y).X n ⧸ B) := Submodule.Quotient.module B
  let Z := ModuleCat.of ℤ ((chains.obj Y).X n ⧸ B)
  let q : (chains.obj Y).X n ⟶ Z := ModuleCat.ofHom B.mkQ
  have he : q = 0 := by
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj Y) (R := R) (n := n)
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact (Submodule.Quotient.mk_eq_zero B).mpr (h x c)
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change q z = 0
  rw [he]
  rfl

theorem iterate_fill (s : X ⟶ X) (H : Homotopy (𝟙 X) s)
    (hs : ∀ n z, Small a f n z → Small a f n (s.f n z))
    (ht : ∀ n z, Small a f n z → Small a f (n+1) (H.hom n (n+1) z))
    (n k : ℕ) (z : X.X (n+1)) (hz : Small a f n (X.d (n+1) n z))
    (hk : Small a f (n+1) ((s.f (n+1))^[k] z)) :
    ∃ t, Small a f (n+1) (z - X.d (n+2) (n+1) t) := by
  induction k generalizing z with
  | zero => exact ⟨0,by rw [map_zero,sub_zero]; exact hk⟩
  | succ k ih =>
    have hh : Small a f n (X.d (n+1) n (s.f (n+1) z)) := by rw [move]; exact hs _ _ hz
    obtain ⟨t,h⟩ := ih _ hh hk
    have e := H.comm (n+1)
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at e
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) z
    change z = H.hom n (n+1) (X.d (n+1) n z) + X.d (n+2) (n+1) (H.hom (n+1) (n+2) z)
      + s.f (n+1) z at eq
    refine ⟨H.hom (n+1) (n+2) z + t, ?_⟩
    rw [map_add]
    have hj : z - (X.d (n+2) (n+1) (H.hom (n+1) (n+2) z) + X.d (n+2) (n+1) t) =
        H.hom n (n+1) (X.d (n+1) n z) + (s.f (n+1) z - X.d (n+2) (n+1) t) := by
      nth_rw 1 [eq]
      abel
    rw [hj]
    exact (ht _ _ hz).add h

end
end MO406199.MV

namespace MO406199.MV

def Shrinking : Prop :=
  ∀ {X U V : TopCat.{0}} (a : U ⟶ X) (f : V ⟶ X),
    IsOpenEmbedding a → IsOpenEmbedding f → Set.range a ∪ Set.range f = Set.univ →
    ∃ s : chains.obj X ⟶ chains.obj X, ∃ H : Homotopy (𝟙 (chains.obj X)) s,
      (∀ n z, Small (chains.map a) (chains.map f) n z →
        Small (chains.map a) (chains.map f) n (s.f n z)) ∧
      (∀ n z, Small (chains.map a) (chains.map f) n z →
        Small (chains.map a) (chains.map f) (n+1) (H.hom n (n+1) z)) ∧
      ∀ n (x : Sx X n) (c : R), ∀ᶠ k : ℕ in atTop,
        Small (chains.map a) (chains.map f) n ((s.f n)^[k] ((TopCat.toSSet.obj X).ιChainComplex (R := R) x c))

theorem small_of_shrinking (shrink : Shrinking) : SmallChains := by
  intro X U V a f ha hf hc
  obtain ⟨s,H,hs,ht,hk⟩ := shrink a f ha hf hc
  intro n z hz
  have h : ∀ᶠ k : ℕ in atTop, Small (chains.map a) (chains.map f) (n+1)
      ((s.f (n+1))^[k] z) :=
    eventually_all (n+1) (eventual (chains.map a) (chains.map f) s (n+1)) (hk _) z
  obtain ⟨k,hk⟩ := h.exists
  exact iterate_fill s H hs ht n k z hz hk

end MO406199.MV

namespace MO406199.Icosa
open Collar

theorem reduce_to_subdivision (shrink : MV.Shrinking)
    (base : ∀ r : Port P, r.e.symm 0 = projection 1 → Acyclic (r.holeᶜ : Set P)) :
    type_of% @OMA.S_mo_406199.main :=
  assemble_chain (MV.specialize (MV.small_of_shrinking shrink)) base

end MO406199.Icosa

end

section

open OMA.S_mo_406199 Metric Topology
open scoped Topology

namespace MO406199.Collar
noncomputable section

def expand (t : unitInterval) (u : E3) := max 1 (t.val / ‖u‖) • u

theorem expand_norm (t : unitInterval) {u : E3} (hu : u ≠ 0) :
    ‖expand t u‖ = max ‖u‖ t.val := by
  rw [expand, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)), max_mul_of_nonneg _ _ (norm_nonneg _), one_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

theorem expand_fixed (t : unitInterval) {u : E3} (hu : 1 ≤ ‖u‖) :
    expand t u = u := by
  rw [expand, max_eq_left ((div_le_one (zero_lt_one.trans_le hu)).mpr
    (t.property.2.trans hu)),one_smul]

namespace Port

variable {P : Type} [TopologicalSpace P] (a : Port P)

open scoped Classical in
def push (t : unitInterval) (x : P) : P :=
  if x ∈ a.e.source then a.e.symm (expand t (a.e x)) else x

theorem coord_ne {x : P} (hx : x ≠ a.e.symm 0) (hs : x ∈ a.e.source) :
    a.e x ≠ 0 := fun h => hx ((a.e.left_inv hs).symm.trans (congrArg a.e.symm h))

theorem expand_mem (t : unitInterval) {x : P} (hx : x ≠ a.e.symm 0) (hs : x ∈ a.e.source) :
    expand t (a.e x) ∈ a.e.target := by
  by_cases he : 1 ≤ ‖a.e x‖
  · rw [expand_fixed t he]
    exact a.e.map_source hs
  apply a.small
  rw [expand_norm _ (a.coord_ne hx hs)]
  exact max_le (by linarith) (t.property.2.trans (by norm_num))

theorem push_outside (t : unitInterval) {x : P} (hx : x ∉ patch a.e) :
    a.push t x = x := by
  unfold push
  split
  next hs =>
    have h : 1 ≤ ‖a.e x‖ := by
      by_contra! k
      exact hx ⟨_,mem_closedBall_zero_iff.mpr (by linarith),a.e.left_inv hs⟩
    rw [expand_fixed _ h, a.e.left_inv hs]
  rfl

theorem push_cont [T2Space P] {Y : Type} [TopologicalSpace Y]
    {t : Y → unitInterval} {f : Y → P} (ht : Continuous t) (hf : Continuous f)
    (ha : ∀ y, f y ≠ a.e.symm 0) : Continuous (fun y => a.push (t y) (f y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hs : f y ∈ a.e.source
  · have hu := (a.e.continuousAt hs).comp (f := f) hf.continuousAt
    have hv : ContinuousAt (fun z => expand (t z) (a.e (f z))) y :=
      (continuousAt_const.max ((continuous_subtype_val.comp ht).continuousAt.div
        hu.norm (norm_ne_zero_iff.mpr (a.coord_ne (ha y) hs)))).smul hu
    apply ((a.e.continuousAt_symm (a.expand_mem (t y) (ha y) hs)).comp
      (f := fun z => expand (t z) (a.e (f z))) (x := y) hv).congr
    filter_upwards [hf.continuousAt (a.e.open_source.mem_nhds hs)] with z hz
    simp only [Function.comp_apply, push, if_pos (show f z ∈ a.e.source from hz)]
  have ho : f y ∉ patch a.e := by
    rintro ⟨u,hu,he⟩
    exact hs (he ▸ a.e.map_target (a.full hu))
  apply hf.continuousAt.congr
  filter_upwards [hf.continuousAt ((patch_compact a.e a.full).isClosed.isOpen_compl.mem_nhds ho)]
    with z hz
  exact (a.push_outside _ hz).symm

theorem off_center {x : P} (hx : x ∉ a.hole) : x ≠ a.e.symm 0 := by
  rintro rfl
  exact hx ⟨0,mem_closedBall_zero_iff.mpr (by norm_num),rfl⟩

theorem push_mem {x : P} (hx : x ≠ a.e.symm 0) (t : unitInterval)
    (h : x ∉ a.hole ∨ t = 1) : a.push t x ∉ a.hole := by
  by_cases hs : x ∈ a.e.source
  · rw [push,if_pos hs]
    rintro ⟨v,hv,he⟩
    have hk := mem_closedBall_zero_iff.mp hv
    have eq := a.e.symm.injOn (a.small (by linarith : ‖v‖ ≤ 2)) (a.expand_mem t hx hs) he
    rw [eq, expand_norm _ (a.coord_ne hx hs), max_le_iff] at hk
    rcases h with h | rfl
    · exact h ⟨_,mem_closedBall_zero_iff.mpr hk.1,a.e.left_inv hs⟩
    have := hk.2
    norm_num at this
  rw [push,if_neg hs]
  rintro ⟨v,hv,rfl⟩
  have hk := mem_closedBall_zero_iff.mp hv
  exact hs (a.e.map_target (a.small (by linarith)))

theorem push_zero (x : P) : a.push 0 x = x := by
  unfold push
  split
  next hs =>
    have h : expand 0 (a.e x) = a.e x := by simp [expand]
    rw [h,a.e.left_inv hs]
  rfl

theorem acyclic_hole [T2Space P] (h : Acyclic ({a.e.symm 0}ᶜ : Set P)) :
    Acyclic (a.holeᶜ : Set P) := by
  let X := (a.holeᶜ : Set P)
  let Y := ({a.e.symm 0}ᶜ : Set P)
  let f : C(X,Y) := ⟨fun x => ⟨x.val,a.off_center x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(Y,X) := ⟨fun x => ⟨a.push 1 x.val,a.push_mem x.property 1 (Or.inr rfl)⟩,
    (a.push_cont (t := fun _ : Y => 1) continuous_const continuous_subtype_val
      (fun x => x.property)).subtype_mk _⟩
  apply Acyclic.of_retract f g _ h
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun z => ⟨a.push z.1 z.2.val,
    a.push_mem (a.off_center z.2.property) _ (Or.inl z.2.property)⟩, ?_⟩,
    fun x => Subtype.ext (a.push_zero x.val),fun _ => rfl⟩⟩
  exact (a.push_cont (Y := unitInterval × X) continuous_fst
    (continuous_subtype_val.comp continuous_snd)
    (fun z => a.off_center z.2.property)).subtype_mk _

end Port
end
end MO406199.Collar

namespace MO406199.Icosa

open Collar

theorem reduce_to_point (small : MV.SmallChains)
    (base : Acyclic ({projection 1}ᶜ : Set P)) : type_of% @OMA.S_mo_406199.main := by
  apply assemble_chain (MV.specialize small)
  intro r hr
  apply r.acyclic_hole
  rwa [hr]

end MO406199.Icosa

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

open FreeAbelianGroup

abbrev A (X : Type) (p : ℕ) := FreeAbelianGroup (Fin p → X)
variable {X Y : Type} {p : ℕ}

def push (f : X → Y) : A X p →+ A Y p :=
  lift fun v => of (f ∘ v)

def cone (x : X) : A X p →+ A X (p+1) :=
  lift fun v => of (Fin.cons x v : Fin (p+1) → X)

def bd : A X (p+1) →+ A X p :=
  lift fun v => ∑ i : Fin (p+1), (-1 : ℤ)^i.val • of (v ∘ i.succAbove)

theorem push_bd (f : X → Y) (z : A X (p+1)) :
    push f (bd z) = bd (push f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of v => simp [push, bd, map_zsmul, Function.comp_assoc]
  | _ => simp_all

theorem push_cone (f : X → Y) (x : X) (z : A X p) :
    push f (cone x z) = cone (f x) (push f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of v => simp [push, cone, Fin.comp_cons]
  | _ => simp_all

theorem bd_cone (x : X) (z : A X (p+1)) :
    bd (cone x z) = z - cone x (bd z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of v =>
    have h (i : Fin (p+1)) : (Fin.cons x v : Fin (p+2) → X) ∘ i.succ.succAbove =
        Fin.cons x (v ∘ i.succAbove) := by
      funext j
      cases j using Fin.cases <;> simp
    simp only [cone, bd, lift_apply_of, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    simp [h,pow_succ,Finset.sum_neg_distrib,sub_eq_add_neg]
  | zero => simp
  | neg v ih => rw [map_neg,map_neg,map_neg,map_neg,ih]; abel
  | add v w ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]; abel

theorem bd_bd (z : A X (p+2)) : bd (bd z) = 0 := by
  induction p with
  | zero =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      have h (w : Fin 1 → X) : bd (of w) = of (Fin.elim0 : Fin 0 → X) := by
        rw [bd,lift_apply_of,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul]
        exact congrArg of (Subsingleton.elim _ _)
      have e : bd (of v) = ∑ i : Fin 2, (-1 : ℤ)^i.val • of (v ∘ i.succAbove) :=
        lift_apply_of _ _
      rw [e,Fin.sum_univ_two,map_add,map_zsmul,map_zsmul,h,h]
      simp
    | _ => simp_all
  | succ p ih =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      rw [← Fin.cons_self_tail v]
      have he : of (Fin.cons (v 0) (Fin.tail v) : Fin (p+3) → X) =
          cone (v 0) (of (Fin.tail v)) := by simp [cone]
      rw [he, bd_cone, map_sub, bd_cone, ih, map_zero, sub_zero, sub_self]
    | _ => simp_all

abbrev Center (X : Type) := ∀ {p : ℕ}, (Fin (p+1) → X) → X

def sd (b : Center X) (p : ℕ) : A X p →+ A X p := match p with
  | 0 => AddMonoidHom.id _
  | p+1 => lift fun v => cone (b v) (sd b p (bd (of v)))

def prism (b : Center X) (p : ℕ) : A X p →+ A X (p+1) := match p with
  | 0 => 0
  | p+1 => lift fun v =>
    cone (b v) (of v - sd b (p+1) (of v) - prism b p (bd (of v)))

variable (b : Center X)

theorem sd_of (v : Fin (p+1) → X) :
    sd b (p+1) (of v) = cone (b v) (sd b p (bd (of v))) := by
  rw [sd,lift_apply_of]

theorem bd_sd (p : ℕ) (z : A X (p+1)) : bd (sd b (p+1) z) = sd b p (bd z) := by
  induction p with
  | zero =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      rw [sd_of,sd]
      simp [bd,cone]
    | _ => simp_all
  | succ p ih =>
    induction z using FreeAbelianGroup.induction_on with
    | of v => rw [sd_of,bd_cone,ih,bd_bd,map_zero,map_zero,sub_zero]
    | _ => simp_all

theorem bd_prism (p : ℕ) (z : A X (p+1)) :
    bd (prism b (p+1) z) = z - sd b (p+1) z - prism b p (bd z) := by
  induction p with
  | zero =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      have e : prism b 1 (of v) = cone (b v)
          (of v - sd b 1 (of v) - prism b 0 (bd (of v))) := by
        conv => lhs; rw [prism,lift_apply_of]
      rw [e,bd_cone,map_sub bd,map_sub bd,bd_sd]
      simp [show prism b 0 = 0 by rw [prism],show sd b 0 = AddMonoidHom.id _ by rw [sd]]
    | zero => simp
    | neg v ih => simp only [map_neg,ih]; abel
    | add v w ih jh => simp only [map_add,ih,jh]; abel
  | succ p ih =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      rw [prism,lift_apply_of,bd_cone,map_sub bd,map_sub bd,bd_sd,ih,bd_bd,map_zero,
        sub_zero,sub_self,map_zero,sub_zero]
    | zero => simp
    | neg v ih' => simp only [map_neg,ih']; abel
    | add v w hv hw => simp only [map_add,hv,hw]; abel

variable (c : Center Y) (f : X → Y)
  (hf : ∀ {n : ℕ} (v : Fin (n+1) → X), f (b v) = c (f ∘ v))
include hf

theorem push_sd (n : ℕ) (z : A X n) :
    push f (sd b n z) = sd c n (push f z) := by
  induction n with
  | zero => simp [sd]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      rw [sd_of, push_cone, ih, push_bd, hf]
      simp only [push,lift_apply_of,sd_of]
    | _ => simp_all

theorem push_prism (n : ℕ) (z : A X n) :
    push f (prism b n z) = prism c n (push f z) := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | of v =>
      rw [prism,lift_apply_of,push_cone,map_sub (push f),map_sub (push f),ih,push_bd,
        push_sd b c f hf,hf,prism]
      simp only [push,lift_apply_of]
    | _ => simp_all

end
end MO406199.MV.Bary

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

abbrev D (p : ℕ) := stdSimplex ℝ (Fin p)
variable {p n m : ℕ}

theorem total (x : D p) : ∑ i, x.val i = 1 := x.property.2

def blend (v : Fin p → D n) : C(D p, D n) :=
  ⟨fun t => ⟨fun j => ∑ i, t.val i * (v i).val j, fun _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 _) ((v i).property.1 _), by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, total, mul_one]⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

abbrev verts (p : ℕ) : Fin p → D p := stdSimplex.vertex

theorem blend_verts : blend (verts p) = ContinuousMap.id _ := by
  ext t j
  simp [blend,Pi.single_apply]

theorem blend_vertex (v : Fin p → D n) (i : Fin p) :
    blend v (verts p i) = v i := by
  ext j
  simp [blend,verts,Pi.single_apply]

theorem blend_comp (v : Fin p → D n) (w : Fin m → D p) :
    (blend v).comp (blend w) = blend (blend v ∘ w) := by
  ext t j
  change ∑ i, (∑ k, t.val k * (w k).val i) * (v i).val j =
    ∑ k, t.val k * ∑ i, (w k).val i * (v i).val j
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem blend_face (v : Fin p → D n) (f : Fin m → Fin p) (t : D m) :
    blend v (stdSimplex.map f t) = blend (v ∘ f) t := by
  ext j
  change ∑ i, (FunOnFinite.linearMap ℝ ℝ f t.val) i * (v i).val j =
    ∑ i, t.val i * (v (f i)).val j
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => t.val i * (v (f i)).val j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FunOnFinite.linearMap_apply_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]

def center (v : Fin (p+1) → D n) : D n := blend v stdSimplex.barycenter

theorem blend_center (v : Fin p → D n) (w : Fin (m+1) → D p) :
    blend v (center w) = center (blend v ∘ w) :=
  DFunLike.congr_fun (blend_comp v w) _

theorem blend_dist {r : ℝ} (v : Fin p → D n) (x : D n)
    (hv : ∀ i, dist (v i) x ≤ r) (t : D p) : dist (blend v t) x ≤ r := by
  have he : (blend v t).val - x.val = ∑ i, t.val i • ((v i).val - x.val) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,t.property.2,one_smul]
    congr 1
    funext j
    simp [blend,Finset.sum_apply]
  change dist (blend v t).val x.val ≤ r
  rw [dist_eq_norm,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => t.val i * r)
    fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (t.property.1 i),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hv i) (t.property.1 _)
  · rw [← Finset.sum_mul,t.property.2,one_mul]

def factor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

theorem center_dist {r : ℝ} (v : Fin (p+1) → D n)
    (hv : ∀ i j, dist (v i) (v j) ≤ r) (j : Fin (p+1)) :
    dist (center v) (v j) ≤ factor (p+1) * r := by
  let t : D (p+1) := stdSimplex.barycenter
  have he : (center v).val - (v j).val =
      ∑ i ∈ Finset.univ.erase j, t.val i • ((v i).val - (v j).val) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    simp only [sub_self,smul_zero,sub_zero, smul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_smul,t.property.2,one_smul]
    congr 1
    funext k
    simp [center,blend,Finset.sum_apply,t]
  change dist (center v).val (v j).val ≤ _
  rw [dist_eq_norm,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => t.val i * r)
    fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (t.property.1 i),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hv i j) (t.property.1 _)
  · rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ j),t.property.2]
    rw [show t.val j = ((p+1 : ℕ) : ℝ)⁻¹ by simp [t,stdSimplex.barycenter]]
    rfl

theorem blend_diam {r : ℝ} (v : Fin p → D n) (hv : ∀ i j, dist (v i) (v j) ≤ r)
    (t u : D p) : dist (blend v t) (blend v u) ≤ r := by
  apply blend_dist
  intro i
  rw [dist_comm]
  exact blend_dist v _ (fun j => hv j i) u

theorem factor_bounds (p : ℕ) : 0 ≤ factor (p+1) ∧ factor (p+1) < 1 := by
  unfold factor
  constructor
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  · exact sub_lt_self _ (by positivity)

end
end MO406199.MV.Bary

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

open FreeAbelianGroup

variable {n p : ℕ}

abbrev bary (n : ℕ) : Center (D n) := fun v => center v

def Bound (v : Fin p → D n) (r : ℝ) := ∀ i j, dist (v i) (v j) ≤ r

def Refines (v w : Fin p → D n) (r : ℝ) :=
  (∀ i, ∃ t, w i = blend v t) ∧ Bound w (factor p * r)

theorem factor_mono (p : ℕ) : factor (p+1) ≤ factor (p+2) := by
  unfold factor
  apply sub_le_sub_left
  exact inv_anti₀ (by positivity) (by push_cast; linarith)

theorem cons_refines {r : ℝ} (hr : 0 ≤ r) (v : Fin (p+2) → D n) (hv : Bound v r)
    (i : Fin (p+2)) (w : Fin (p+1) → D n) (hw : Refines (v ∘ i.succAbove) w r) :
    Refines v (Fin.cons (center v) w) r := by
  have h (j : Fin (p+1)) : ∃ t, w j = blend v t := by
    obtain ⟨t,ht⟩ := hw.1 j
    exact ⟨stdSimplex.map i.succAbove t, ht.trans (blend_face _ _ _).symm⟩
  have e (j : Fin (p+1)) : dist (w j) (center v) ≤ factor (p+2) * r := by
    obtain ⟨t,ht⟩ := h j
    rw [ht]
    exact blend_dist v _ (fun k => by rw [dist_comm]; exact center_dist v hv k) t
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨stdSimplex.barycenter,rfl⟩
    | succ j => exact h j
  intro j k
  cases j using Fin.cases <;> cases k using Fin.cases <;> simp only [Fin.cons_succ,Fin.cons_zero]
  · rw [dist_self]
    exact mul_nonneg (factor_bounds _).1 hr
  · rw [dist_comm]; apply e
  · apply e
  · exact (hw.2 _ _).trans (mul_le_mul_of_nonneg_right (factor_mono _) hr)

theorem sd_bound {r : ℝ} (hr : 0 ≤ r) (v : Fin (p+1) → D n) (hv : Bound v r)
    (B : AddSubgroup (A (D n) (p+1))) (hB : ∀ w, Refines v w r → of w ∈ B) :
    sd (bary _) (p+1) (of v) ∈ B := by
  induction p with
  | zero =>
    rw [sd_of,sd]
    rw [AddMonoidHom.id_apply,bd,lift_apply_of,Fin.sum_univ_one,
      Fin.val_zero,pow_zero,one_smul,cone,lift_apply_of]
    apply hB
    constructor
    · intro i
      have : i = 0 := by omega
      subst i
      exact ⟨stdSimplex.barycenter,rfl⟩
    intro i j
    rw [show i = j by omega,dist_self]
    exact mul_nonneg (factor_bounds _).1 hr
  | succ p ih =>
    rw [sd_of,bd,lift_apply_of,map_sum,map_sum]
    apply B.sum_mem
    intro i _
    rw [map_zsmul,map_zsmul]
    apply B.zsmul_mem
    exact ih (v ∘ i.succAbove) (fun j k => hv _ _) (B.comap (cone (center v)))
      (fun w hw => by
        change cone (center v) (of w) ∈ B
        rw [cone,lift_apply_of]
        exact hB _ (cons_refines hr v hv i w hw))

def repeatSd (n p k : ℕ) : A (D n) p →+ A (D n) p := match k with
  | 0 => AddMonoidHom.id _
  | k+1 => (repeatSd n p k).comp (sd (bary _) p)

theorem repeat_bound {r : ℝ} (hr : 0 ≤ r) (v : Fin (p+1) → D n) (hv : Bound v r)
    (k : ℕ) (B : AddSubgroup (A (D n) (p+1)))
    (hB : ∀ w, Bound w (factor (p+1)^k * r) → of w ∈ B) :
    repeatSd n (p+1) k (of v) ∈ B := by
  induction k generalizing r v with
  | zero =>
    rw [repeatSd]
    exact hB v (by simpa using hv)
  | succ k ih =>
    rw [repeatSd]
    apply sd_bound hr v hv (B.comap (repeatSd n (p+1) k))
    intro w hw
    apply ih (mul_nonneg (factor_bounds _).1 hr) w hw.2
    rw [← mul_assoc,← pow_succ]
    exact hB

theorem initial_bound (n : ℕ) : Bound (verts n) 1 := by
  intro i j
  change dist (verts n i).val (verts n j).val ≤ 1
  rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
  intro k
  simp [Pi.single_apply,Real.dist_eq]
  split_ifs <;> norm_num

end
end MO406199.MV.Bary

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

open FreeAbelianGroup Preadditive

variable {X Y : TopCat.{0}} {p n m : ℕ}

abbrev Cn (X : TopCat.{0}) (n : ℕ) := (chains.obj X).X n
abbrev gen (x : Sx X n) : R ⟶ Cn X n :=
  (TopCat.toSSet.obj X).ιChainComplex x
abbrev param (x : Sx X n) : C(D (n+1), X) := X.toSSetObjEquiv (.op ⦋n⦌) x

def restrictS (x : Sx X n) (v : Fin (p+1) → D (n+1)) : Sx X p :=
  (X.toSSetObjEquiv (.op ⦋p⦌)).symm ((param x).comp (blend v))

def realize (x : Sx X n) : A (D (n+1)) (p+1) →+ (R ⟶ Cn X p) :=
  lift fun v => gen (restrictS x v)

theorem res_id (x : Sx X n) : restrictS x (verts (n+1)) = x := by
  unfold restrictS
  rw [blend_verts]
  rfl

theorem res_comp (x : Sx X n) (v : Fin (p+1) → D (n+1)) (w : Fin (m+1) → D (p+1)) :
    restrictS (restrictS x v) w = restrictS x (blend v ∘ w) := by
  apply (X.toSSetObjEquiv (.op ⦋m⦌)).injective
  change ((param x).comp (blend v)).comp (blend w) = (param x).comp (blend (blend v ∘ w))
  rw [ContinuousMap.comp_assoc, blend_comp]

theorem res_face (x : Sx X n) (v : Fin (p+2) → D (n+1)) (i : Fin (p+2)) :
    (TopCat.toSSet.obj X).δ i (restrictS x v) = restrictS x (v ∘ i.succAbove) := by
  apply (X.toSSetObjEquiv (.op ⦋p⦌)).injective
  apply ContinuousMap.ext
  intro t
  exact congrArg (param x) (blend_face v i.succAbove t)

theorem realize_of (x : Sx X n) (v : Fin (p+1) → D (n+1)) :
    realize x (of v) = gen (restrictS x v) := lift_apply_of _ _

theorem realize_id (x : Sx X n) :
    realize x (of (verts (n+1))) = gen x := by rw [realize_of,res_id]

theorem realize_comp (x : Sx X n) (v : Fin (p+1) → D (n+1)) (z : A (D (p+1)) (m+1)) :
    realize (restrictS x v) z = realize x (push (blend v) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of w => simp only [realize_of,res_comp,push,lift_apply_of]
  | _ => simp_all

theorem realize_bd (x : Sx X n) (z : A (D (n+1)) (p+2)) :
    realize x z ≫ (chains.obj X).d (p+1) p = realize x (bd z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of v =>
    rw [realize_of]
    erw [SSet.ιChainComplex_d]
    simp only [bd,lift_apply_of,map_sum,map_zsmul,realize_of,res_face]
    rfl
  | _ => simp_all [add_comp,neg_comp]

def op (X : TopCat.{0}) (z : A (D (n+1)) (p+1)) : Cn X n ⟶ Cn X p :=
  Limits.Sigma.desc fun x : Sx X n => realize x z

theorem gen_op (x : Sx X n) (z : A (D (n+1)) (p+1)) :
    gen x ≫ op X z = realize x z :=
  Limits.Sigma.ι_desc _ _

theorem natural (f : Y ⟶ X) (z : A (D (n+1)) (p+1)) :
    (chains.map f).f n ≫ op X z = op Y z ≫ (chains.map f).f p := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj Y) (R := R) (n := n)
  intro y
  erw [← Category.assoc,← Category.assoc]
  erw [SSet.ι_chainComplexMap_f,gen_op,gen_op]
  induction z using FreeAbelianGroup.induction_on with
  | of v =>
    rw [realize_of,realize_of]
    erw [SSet.ι_chainComplexMap_f]
    rfl
  | _ => simp_all [add_comp,neg_comp]

theorem small_op {U V : TopCat.{0}} (a : U ⟶ X) (f : V ⟶ X)
    (z : A (D (n+1)) (p+1)) (w : Cn X n)
    (hw : Small (chains.map a) (chains.map f) n w) :
    Small (chains.map a) (chains.map f) p (op X z w) := by
  obtain ⟨u,v,rfl⟩ := hw
  refine ⟨op U z u, op V z v, ?_⟩
  rw [map_add,← ModuleCat.comp_apply,← ModuleCat.comp_apply,natural,natural]
  rfl

abbrev mid (n : ℕ) : Center (D n) := fun v => center v

def subdiv (X : TopCat.{0}) (p : ℕ) := op X (sd (mid _) (p+1) (of (verts (p+1))))
def deform (X : TopCat.{0}) (p : ℕ) := op X (prism (mid _) (p+1) (of (verts (p+1))))

theorem realize_subdiv (x : Sx X n) (z : A (D (n+1)) (p+1)) :
    realize x z ≫ subdiv X p = realize x (sd (mid _) (p+1) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of v =>
    rw [realize_of,subdiv,gen_op,realize_comp,push_sd _ (mid _) _ (blend_center v)]
    have h : blend v ∘ verts (p+1) = v := funext (blend_vertex v)
    simp only [push,lift_apply_of,h]
  | _ => simp_all [add_comp,neg_comp]

theorem realize_deform (x : Sx X n) (z : A (D (n+1)) (p+1)) :
    realize x z ≫ deform X p = realize x (prism (mid _) (p+1) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | of v =>
    rw [realize_of,deform,gen_op,realize_comp,push_prism _ (mid _) _ (blend_center v)]
    have h : blend v ∘ verts (p+1) = v := funext (blend_vertex v)
    simp only [push,lift_apply_of,h]
  | _ => simp_all [add_comp,neg_comp]

end
end MO406199.MV.Bary

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

open FreeAbelianGroup Preadditive

variable (X : TopCat.{0})

def chainSd : chains.obj X ⟶ chains.obj X where
  f := subdiv X
  comm' := by
    intro i j hij
    change j+1 = i at hij
    subst i
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := R) (n := j+1)
    intro x
    change gen x ≫ _ = gen x ≫ _
    rw [← Category.assoc,← Category.assoc,← realize_id x,realize_subdiv,
      realize_bd,realize_bd,realize_subdiv,bd_sd]

def diagonal (i j : ℕ) : Cn X i ⟶ Cn X j :=
  if h : i + 1 = j then h ▸ deform X i else 0

theorem diagonal_succ (i : ℕ) : diagonal X i (i+1) = deform X i := by
  simp [diagonal]

theorem deform_zero : 𝟙 (Cn X 0) =
    deform X 0 ≫ (chains.obj X).d 1 0 + subdiv X 0 := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := R) (n := 0)
  intro x
  change gen x ≫ _ = gen x ≫ _
  rw [Category.comp_id,comp_add,← Category.assoc,← realize_id x,realize_deform,
    realize_bd,bd_prism,realize_subdiv,show prism (mid 1) 0 = 0 by rw [prism]]
  simp

theorem deform_succ (j : ℕ) : 𝟙 (Cn X (j+1)) =
    (chains.obj X).d (j+1) j ≫ deform X j +
    deform X (j+1) ≫ (chains.obj X).d (j+2) (j+1) + subdiv X (j+1) := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := R) (n := j+1)
  intro x
  change gen x ≫ _ = gen x ≫ _
  rw [Category.comp_id,comp_add,comp_add,← Category.assoc,← Category.assoc,← realize_id x,
    realize_bd,realize_deform,realize_deform,realize_bd,bd_prism,realize_subdiv,
    map_sub,map_sub]
  abel

def homSd : Homotopy (𝟙 (chains.obj X)) (chainSd X) where
  hom := diagonal X
  zero := by
    intro i j h
    exact dif_neg h
  comm := by
    intro i
    rw [Homotopy.prevD_chainComplex,diagonal_succ]
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex,zero_add]
      exact deform_zero X
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex,diagonal_succ]
      exact deform_succ X n

end
end MO406199.MV.Bary

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

open FreeAbelianGroup Metric

variable {X U V : TopCat.{0}} {n : ℕ}

theorem iterate_realize (x : Sx X n) (c : R) (z : A (D (n+1)) (n+1)) (k : ℕ) :
    ((chainSd X).f n)^[k] (realize x z c) = realize x (repeatSd (n+1) (n+1) k z) c := by
  induction k generalizing z with
  | zero => rw [repeatSd]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change ((chainSd X).f n)^[k] (subdiv X n (realize x z c)) = _
    rw [← ModuleCat.comp_apply,realize_subdiv,ih,repeatSd]
    rfl

variable (a : U ⟶ X) (f : V ⟶ X)

def acceptable (x : Sx X n) (c : R) : AddSubgroup (A (D (n+1)) (n+1)) where
  carrier := {z | Small (chains.map a) (chains.map f) n (realize x z c)}
  zero_mem' := by
    refine ⟨0,0,?_⟩
    rw [map_zero,map_zero,map_zero,zero_add]
    rfl
  add_mem' := by
    intro z w hz hw
    change Small _ _ _ (realize x (z+w) c)
    rw [map_add]
    exact Small.add hz hw
  neg_mem' := by
    rintro z ⟨u,v,h⟩
    refine ⟨-u,-v,?_⟩
    rw [map_neg,map_neg,map_neg]
    change -(realize x z c) = _
    rw [h,neg_add]

theorem gen_image (a : U ⟶ X) (y : Sx U n) (c : R) :
    gen (simplex a n y) c = (chains.map a).f n (gen y c) := by
  rw [← ModuleCat.comp_apply]
  erw [SSet.ι_chainComplexMap_f]

theorem small_range (ha : IsOpenEmbedding a) (hf : IsOpenEmbedding f)
    (x : Sx X n) (c : R) (v : Fin (n+1) → D (n+1))
    (h : (∀ t, param x (blend v t) ∈ Set.range a) ∨
      (∀ t, param x (blend v t) ∈ Set.range f)) :
    of v ∈ acceptable a f x c := by
  change Small _ _ _ (realize x (of v) c)
  rw [realize_of]
  rcases h with h | h
  · obtain ⟨y,hy⟩ := (supported a ha n (restrictS x v)).mpr h
    exact ⟨gen y c,0,by rw [map_zero,add_zero,← hy,gen_image]⟩
  · obtain ⟨y,hy⟩ := (supported f hf n (restrictS x v)).mpr h
    exact ⟨0,gen y c,by rw [map_zero,zero_add,← hy,gen_image]⟩

theorem cover_radius (ha : IsOpenEmbedding a) (hf : IsOpenEmbedding f)
    (hc : Set.range a ∪ Set.range f = Set.univ) (x : Sx X n) :
    ∃ r > 0, ∀ t : D (n+1), (ball t r ⊆ param x ⁻¹' Set.range a) ∨
      (ball t r ⊆ param x ⁻¹' Set.range f) := by
  let W : Bool → Set (D (n+1)) := fun b =>
    if b then param x ⁻¹' Set.range a else param x ⁻¹' Set.range f
  have ho : ∀ i, IsOpen (W i) := by
    intro i
    cases i
    · exact hf.isOpen_range.preimage (param x).continuous
    · exact ha.isOpen_range.preimage (param x).continuous
  have hu : Set.univ ⊆ ⋃ i, W i := by
    intro t _
    have h : param x t ∈ Set.range a ∪ Set.range f := hc.symm ▸ Set.mem_univ _
    rcases h with h | h
    · exact Set.mem_iUnion.mpr ⟨true,h⟩
    · exact Set.mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hu
  refine ⟨r,hr,fun t => ?_⟩
  obtain ⟨i,hi⟩ := h t (Set.mem_univ _)
  cases i
  · exact Or.inr hi
  · exact Or.inl hi

theorem eventually_gen (ha : IsOpenEmbedding a) (hf : IsOpenEmbedding f)
    (hc : Set.range a ∪ Set.range f = Set.univ) (x : Sx X n) (c : R) :
    ∀ᶠ k : ℕ in atTop, Small (chains.map a) (chains.map f) n
      (((chainSd X).f n)^[k] (gen x c)) := by
  obtain ⟨r,hr,h⟩ := cover_radius a f ha hf hc x
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (factor_bounds n).1 (factor_bounds n).2
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  rw [← realize_id x, iterate_realize]
  apply repeat_bound zero_le_one _ (initial_bound _) k (acceptable a f x c)
  intro v hv
  apply small_range a f ha hf
  have hb (t : D (n+1)) : blend v t ∈ ball (blend v stdSimplex.barycenter) r := by
    apply mem_ball.mpr
    exact (blend_diam v hv _ _).trans_lt (by rwa [mul_one])
  exact (h _).imp (fun he t => he (hb t)) (fun he t => he (hb t))

theorem shrinking : Shrinking := by
  intro X U V a f ha hf hc
  refine ⟨chainSd X,homSd X,?_,?_,fun _ x c => eventually_gen a f ha hf hc x c⟩
  · intro n z hz
    exact small_op a f (sd (mid _) (n+1) (of (verts (n+1)))) z hz
  · intro n z hz
    change Small _ _ _ (diagonal X n (n+1) z)
    rw [diagonal_succ]
    exact small_op a f (prism (mid _) (n+1) (of (verts (n+1)))) z hz

theorem smallChains : SmallChains := small_of_shrinking shrinking

end
end MO406199.MV.Bary

end

section

namespace MO406199.Icosa

theorem reduce_to_acyclic (base : Acyclic ({projection 1}ᶜ : Set P)) :
    type_of% @OMA.S_mo_406199.main :=
  reduce_to_point MV.Bary.smallChains base

end MO406199.Icosa

end

section

open scoped Quaternion

namespace MO406199.Icosa.Golden
noncomputable section

abbrev Z := ℤ × ℤ

def value (u : Z) := (u.1 : ℝ) + u.2 * Real.goldenRatio

def times (u v : Z) : Z :=
  (u.1*v.1 + u.2*v.2, u.1*v.2 + u.2*v.1 + u.2*v.2)

theorem value_inj : Function.Injective value := by
  rintro ⟨p,q⟩ ⟨r,s⟩ h
  simp only [value] at h
  have he : q = s := by
    by_contra hn
    apply Real.goldenRatio_irrational.ne_rat (((r : ℚ) - p) / ((q : ℚ) - s))
    push_cast
    apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hn : (q : ℝ) ≠ s))).mpr
    linarith
  subst s
  have : (p : ℝ) = r := by linarith
  exact Prod.ext (by exact_mod_cast this) rfl

theorem value_times (u v : Z) : value (times u v) = value u * value v := by
  simp only [value,times]
  push_cast
  linear_combination -(u.2 : ℝ) * v.2 * Real.goldenRatio_sq

theorem value_add (u v : Z) : value (u + v) = value u + value v := by
  simp [value]; ring

theorem value_sub (u v : Z) : value (u - v) = value u - value v := by
  simp [value]; ring

structure Code where
  r : Z
  i : Z
  j : Z
  k : Z
  deriving DecidableEq, Inhabited

def quat (x : Code) : ℍ :=
  ⟨value x.r / 2, value x.i / 2, value x.j / 2, value x.k / 2⟩

theorem quat_inj : Function.Injective quat := by
  rintro ⟨r,i,j,k⟩ ⟨s,l,m,n⟩ h
  have e (u v : Z) (he : value u / 2 = value v / 2) : u = v :=
    value_inj (by linarith)
  have hr := e r s (congrArg (fun q : ℍ => q.re) h)
  have hi := e i l (congrArg (fun q : ℍ => q.imI) h)
  have hj := e j m (congrArg (fun q : ℍ => q.imJ) h)
  have hk := e k n (congrArg (fun q : ℍ => q.imK) h)
  rw [hr,hi,hj,hk]

def prod (x y : Code) : Code :=
  ⟨times x.r y.r - times x.i y.i - times x.j y.j - times x.k y.k,
   times x.r y.i + times x.i y.r + times x.j y.k - times x.k y.j,
   times x.r y.j - times x.i y.k + times x.j y.r + times x.k y.i,
   times x.r y.k + times x.i y.j - times x.j y.i + times x.k y.r⟩

def twice (x : Code) : Code := ⟨x.r+x.r,x.i+x.i,x.j+x.j,x.k+x.k⟩

theorem quat_mul {x y z : Code} (h : prod x y = twice z) : quat x * quat y = quat z := by
  have hr := congrArg (value ∘ Code.r) h
  have hi := congrArg (value ∘ Code.i) h
  have hj := congrArg (value ∘ Code.j) h
  have hk := congrArg (value ∘ Code.k) h
  simp only [Function.comp_apply,prod,twice,value_add,value_sub,value_times] at hr hi hj hk
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> simp only [quat] <;> linarith

def first : Code := ⟨(2,0),(0,0),(0,0),(0,0)⟩
def ca : Code := ⟨(1,0),(1,0),(1,0),(1,0)⟩
def cb : Code := ⟨(0,1),(-1,1),(1,0),(0,0)⟩

theorem quat_first : quat first = 1 := by
  apply Quaternion.ext <;> norm_num [first,quat,value]

theorem quat_a : quat ca = a.val := by
  apply Quaternion.ext <;> norm_num [ca,quat,value,a]

theorem quat_b : quat cb = b.val := by
  apply Quaternion.ext <;> norm_num [cb,quat,value,b]
  ring

def near : Z := (0,1)

theorem near_iff (x : Code) : (quat x).re = Real.goldenRatio / 2 ↔ x.r = near := by
  have h : value near = Real.goldenRatio := by simp [near,value]
  change value x.r / 2 = _ ↔ _
  rw [← h,div_left_inj' (by norm_num : (2 : ℝ) ≠ 0),value_inj.eq_iff]

def Low (x : Code) : Prop := x.r.1 ≤ 1 ∧ x.r.2 ≤ 0 ∨ x.r = (-1,1)
instance (x : Code) : Decidable (Low x) := by unfold Low; infer_instance

theorem low_re {x : Code} (h : Low x) : (quat x).re ≤ 1/2 := by
  change value x.r / 2 ≤ _
  rcases h with ⟨hp,hq⟩ | he
  · have hp' : (x.r.1 : ℝ) ≤ 1 := by exact_mod_cast hp
    have hq' : (x.r.2 : ℝ) ≤ 0 := by exact_mod_cast hq
    unfold value
    linarith [mul_nonpos_of_nonpos_of_nonneg hq' (le_trans zero_le_one Real.one_lt_goldenRatio.le)]
  rw [he]
  norm_num [value]
  linarith [Real.goldenRatio_lt_two]

end
end MO406199.Icosa.Golden

end

section

namespace MO406199.Icosa.Golden

abbrev Idx := Fin 120

def codes : List Code := [
    ⟨(2,0),(0,0),(0,0),(0,0)⟩,
    ⟨(1,0),(1,0),(1,0),(1,0)⟩,
    ⟨(0,1),(-1,1),(1,0),(0,0)⟩,
    ⟨(-1,0),(1,0),(1,0),(1,0)⟩,
    ⟨(0,0),(-1,1),(0,1),(1,0)⟩,
    ⟨(0,0),(0,1),(1,0),(-1,1)⟩,
    ⟨(-1,1),(1,0),(0,1),(0,0)⟩,
    ⟨(-2,0),(0,0),(0,0),(0,0)⟩,
    ⟨(0,-1),(0,0),(-1,1),(1,0)⟩,
    ⟨(0,-1),(-1,1),(1,0),(0,0)⟩,
    ⟨(-1,0),(0,0),(0,1),(-1,1)⟩,
    ⟨(0,-1),(1,0),(0,0),(-1,1)⟩,
    ⟨(-1,0),(0,1),(-1,1),(0,0)⟩,
    ⟨(1,-1),(1,0),(0,1),(0,0)⟩,
    ⟨(-1,0),(-1,0),(-1,0),(-1,0)⟩,
    ⟨(0,-1),(1,-1),(-1,0),(0,0)⟩,
    ⟨(0,-1),(-1,0),(0,0),(1,-1)⟩,
    ⟨(0,-1),(-1,0),(0,0),(-1,1)⟩,
    ⟨(0,-1),(0,0),(1,-1),(-1,0)⟩,
    ⟨(0,-1),(0,0),(-1,1),(-1,0)⟩,
    ⟨(0,-1),(1,-1),(1,0),(0,0)⟩,
    ⟨(0,-1),(0,0),(1,-1),(1,0)⟩,
    ⟨(0,-1),(-1,1),(-1,0),(0,0)⟩,
    ⟨(0,-1),(1,0),(0,0),(1,-1)⟩,
    ⟨(1,0),(-1,0),(-1,0),(-1,0)⟩,
    ⟨(0,0),(1,-1),(0,-1),(-1,0)⟩,
    ⟨(0,0),(0,-1),(-1,0),(1,-1)⟩,
    ⟨(1,-1),(-1,0),(0,-1),(0,0)⟩,
    ⟨(0,0),(-1,0),(1,-1),(0,-1)⟩,
    ⟨(1,-1),(0,-1),(0,0),(-1,0)⟩,
    ⟨(-1,0),(0,-1),(1,-1),(0,0)⟩,
    ⟨(-1,0),(0,0),(0,-1),(1,-1)⟩,
    ⟨(1,-1),(0,0),(-1,0),(0,-1)⟩,
    ⟨(-1,0),(1,-1),(0,0),(0,-1)⟩,
    ⟨(-1,0),(-1,0),(-1,0),(1,0)⟩,
    ⟨(-1,0),(0,0),(0,-1),(-1,1)⟩,
    ⟨(0,1),(0,0),(1,-1),(-1,0)⟩,
    ⟨(0,1),(1,-1),(-1,0),(0,0)⟩,
    ⟨(1,0),(0,0),(0,-1),(1,-1)⟩,
    ⟨(0,1),(-1,0),(0,0),(1,-1)⟩,
    ⟨(1,0),(0,-1),(1,-1),(0,0)⟩,
    ⟨(-1,1),(-1,0),(0,-1),(0,0)⟩,
    ⟨(-1,1),(0,0),(-1,0),(0,-1)⟩,
    ⟨(1,0),(1,-1),(0,0),(0,-1)⟩,
    ⟨(-1,1),(0,-1),(0,0),(-1,0)⟩,
    ⟨(0,0),(0,0),(-2,0),(0,0)⟩,
    ⟨(0,0),(-1,1),(0,-1),(-1,0)⟩,
    ⟨(0,0),(-2,0),(0,0),(0,0)⟩,
    ⟨(0,0),(0,-1),(-1,0),(-1,1)⟩,
    ⟨(0,0),(1,-1),(0,-1),(1,0)⟩,
    ⟨(0,1),(1,0),(0,0),(-1,1)⟩,
    ⟨(0,1),(1,0),(0,0),(1,-1)⟩,
    ⟨(0,1),(0,0),(-1,1),(1,0)⟩,
    ⟨(0,1),(0,0),(1,-1),(1,0)⟩,
    ⟨(0,1),(-1,1),(-1,0),(0,0)⟩,
    ⟨(0,1),(0,0),(-1,1),(-1,0)⟩,
    ⟨(0,1),(1,-1),(1,0),(0,0)⟩,
    ⟨(0,1),(-1,0),(0,0),(-1,1)⟩,
    ⟨(1,0),(1,0),(-1,0),(-1,0)⟩,
    ⟨(1,0),(-1,1),(0,0),(0,-1)⟩,
    ⟨(1,0),(-1,0),(-1,0),(1,0)⟩,
    ⟨(1,0),(0,0),(0,-1),(-1,1)⟩,
    ⟨(-1,1),(1,0),(0,-1),(0,0)⟩,
    ⟨(1,0),(-1,0),(1,0),(-1,0)⟩,
    ⟨(1,0),(0,-1),(-1,1),(0,0)⟩,
    ⟨(-1,1),(0,-1),(0,0),(1,0)⟩,
    ⟨(0,0),(1,0),(-1,1),(0,1)⟩,
    ⟨(-1,1),(0,1),(0,0),(1,0)⟩,
    ⟨(1,0),(0,1),(-1,1),(0,0)⟩,
    ⟨(1,0),(0,0),(0,1),(-1,1)⟩,
    ⟨(-1,1),(0,0),(1,0),(0,1)⟩,
    ⟨(1,0),(-1,1),(0,0),(0,1)⟩,
    ⟨(1,0),(1,0),(1,0),(-1,0)⟩,
    ⟨(1,0),(0,0),(0,1),(1,-1)⟩,
    ⟨(1,0),(1,0),(-1,0),(1,0)⟩,
    ⟨(1,0),(0,1),(1,-1),(0,0)⟩,
    ⟨(-1,1),(0,1),(0,0),(-1,0)⟩,
    ⟨(1,0),(-1,0),(1,0),(1,0)⟩,
    ⟨(1,0),(1,-1),(0,0),(0,1)⟩,
    ⟨(-1,1),(0,0),(-1,0),(0,1)⟩,
    ⟨(-1,1),(0,0),(1,0),(0,-1)⟩,
    ⟨(-1,1),(-1,0),(0,1),(0,0)⟩,
    ⟨(1,-1),(0,0),(1,0),(0,1)⟩,
    ⟨(-1,0),(-1,1),(0,0),(0,1)⟩,
    ⟨(1,-1),(0,1),(0,0),(1,0)⟩,
    ⟨(0,0),(0,0),(2,0),(0,0)⟩,
    ⟨(0,0),(1,-1),(0,1),(1,0)⟩,
    ⟨(0,0),(2,0),(0,0),(0,0)⟩,
    ⟨(0,0),(0,1),(1,0),(1,-1)⟩,
    ⟨(0,0),(-1,1),(0,1),(-1,0)⟩,
    ⟨(0,0),(0,0),(0,0),(2,0)⟩,
    ⟨(0,0),(1,0),(1,-1),(0,1)⟩,
    ⟨(0,0),(0,1),(-1,0),(-1,1)⟩,
    ⟨(0,0),(-1,0),(-1,1),(0,1)⟩,
    ⟨(0,0),(1,0),(-1,1),(0,-1)⟩,
    ⟨(0,0),(1,-1),(0,1),(-1,0)⟩,
    ⟨(-1,0),(-1,0),(1,0),(1,0)⟩,
    ⟨(-1,0),(1,-1),(0,0),(0,1)⟩,
    ⟨(-1,0),(1,0),(1,0),(-1,0)⟩,
    ⟨(-1,0),(0,0),(0,1),(1,-1)⟩,
    ⟨(1,-1),(-1,0),(0,1),(0,0)⟩,
    ⟨(-1,0),(1,0),(-1,0),(1,0)⟩,
    ⟨(-1,0),(0,1),(1,-1),(0,0)⟩,
    ⟨(1,-1),(0,1),(0,0),(-1,0)⟩,
    ⟨(1,-1),(0,0),(-1,0),(0,1)⟩,
    ⟨(0,0),(0,-1),(1,0),(-1,1)⟩,
    ⟨(0,0),(0,1),(-1,0),(1,-1)⟩,
    ⟨(1,-1),(0,0),(1,0),(0,-1)⟩,
    ⟨(-1,0),(-1,0),(1,0),(-1,0)⟩,
    ⟨(-1,0),(0,-1),(-1,1),(0,0)⟩,
    ⟨(1,-1),(0,-1),(0,0),(1,0)⟩,
    ⟨(-1,0),(1,0),(-1,0),(-1,0)⟩,
    ⟨(-1,0),(-1,1),(0,0),(0,-1)⟩,
    ⟨(1,-1),(1,0),(0,-1),(0,0)⟩,
    ⟨(0,0),(-1,0),(1,-1),(0,1)⟩,
    ⟨(0,0),(0,-1),(1,0),(1,-1)⟩,
    ⟨(0,0),(-1,1),(0,-1),(1,0)⟩,
    ⟨(0,0),(1,0),(1,-1),(0,-1)⟩,
    ⟨(0,0),(0,0),(0,0),(-2,0)⟩,
    ⟨(0,0),(-1,0),(-1,1),(0,-1)⟩]

def code (i : Idx) : Code := codes.get i

def nextA (i : Idx) : Idx := ([
    1, 3, 5, 7, 9, 11, 12, 14, 16, 18, 19, 15, 22, 23, 24, 26,
    28, 29, 25, 32, 33, 30, 27, 31, 0, 37, 39, 40, 36, 43, 44, 41,
    38, 42, 47, 48, 50, 52, 53, 2, 56, 57, 54, 51, 55, 60, 61, 63,
    64, 65, 66, 67, 4, 70, 71, 68, 6, 69, 74, 75, 77, 78, 79, 72,
    73, 81, 8, 83, 84, 13, 10, 82, 87, 88, 90, 91, 92, 85, 86, 93,
    76, 89, 20, 17, 21, 98, 99, 101, 102, 103, 96, 97, 104, 100, 106, 94,
    108, 109, 111, 112, 107, 34, 35, 113, 110, 95, 116, 117, 118, 119, 115, 45,
    46, 49, 105, 80, 114, 62, 58, 59] : List Idx).get i

def nextB (i : Idx) : Idx := ([
    2, 4, 6, 8, 10, 3, 13, 15, 17, 7, 20, 21, 11, 9, 25, 27,
    14, 30, 31, 18, 16, 34, 35, 22, 36, 38, 24, 41, 42, 28, 26, 45,
    46, 32, 48, 49, 51, 0, 54, 55, 39, 37, 58, 59, 43, 61, 62, 44,
    40, 60, 1, 68, 69, 52, 50, 72, 73, 56, 75, 76, 57, 53, 74, 80,
    63, 64, 82, 66, 5, 85, 86, 70, 88, 89, 71, 67, 87, 81, 77, 78,
    94, 95, 96, 97, 83, 99, 100, 84, 12, 98, 93, 90, 91, 105, 103, 107,
    109, 110, 23, 19, 108, 104, 101, 102, 114, 115, 92, 112, 33, 29, 47, 113,
    111, 116, 65, 119, 79, 106, 117, 118] : List Idx).get i

def parent (i : Idx) : Idx × Bool := ([
    (0, false), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0),
    (3, 1), (4, 0), (4, 1), (5, 0), (6, 0), (6, 1), (7, 0), (7, 1),
    (8, 0), (8, 1), (9, 0), (10, 0), (10, 1), (11, 1), (12, 0), (13, 0),
    (14, 0), (14, 1), (15, 0), (15, 1), (16, 0), (17, 0), (17, 1), (18, 1),
    (19, 0), (20, 0), (21, 1), (22, 1), (24, 1), (25, 0), (25, 1), (26, 0),
    (27, 0), (27, 1), (28, 1), (29, 0), (30, 0), (31, 1), (32, 1), (34, 0),
    (34, 1), (35, 1), (36, 0), (36, 1), (37, 0), (38, 0), (38, 1), (39, 1),
    (40, 0), (41, 0), (42, 1), (43, 1), (45, 0), (45, 1), (46, 1), (47, 0),
    (48, 0), (49, 0), (50, 0), (51, 0), (51, 1), (52, 1), (53, 0), (54, 0),
    (55, 1), (56, 1), (58, 0), (58, 1), (59, 1), (60, 0), (61, 0), (62, 0),
    (63, 1), (65, 0), (66, 1), (67, 0), (68, 0), (69, 1), (70, 1), (72, 0),
    (72, 1), (73, 1), (74, 0), (75, 0), (76, 0), (79, 0), (80, 1), (81, 1),
    (82, 1), (83, 1), (85, 0), (85, 1), (86, 1), (87, 0), (88, 0), (89, 0),
    (92, 0), (93, 1), (94, 0), (95, 1), (96, 0), (96, 1), (97, 1), (98, 0),
    (99, 0), (103, 0), (104, 1), (105, 1), (106, 0), (107, 0), (108, 0), (109, 0)] : List (Idx × Bool)).get i

def nearby (i : Fin 12) : Idx := ([2, 36, 37, 39, 50, 51, 52, 53, 54, 55, 56, 57] : List Idx).get i

theorem start : code 0 = first := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem steps : ∀ i : Idx, prod (code i) ca = twice (code (nextA i)) ∧
    prod (code i) cb = twice (code (nextB i)) := by decide +kernel

set_option maxRecDepth 4096 in
theorem parents : ∀ i : Idx, i = 0 ∨ (parent i).1 < i ∧
    (if (parent i).2 then nextB else nextA) (parent i).1 = i := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem unique_codes : codes.Nodup := by decide +kernel

theorem code_inj : Function.Injective code := List.nodup_iff_injective_get.mp unique_codes

set_option maxRecDepth 4096 in
theorem classify : ∀ i : Idx, i = 0 ∨ (code i).r = near ∨ Low (code i) := by decide +kernel

set_option maxRecDepth 4096 in
theorem neighbors : ∀ i : Idx, (code i).r = near ↔ ∃ j : Fin 12, nearby j = i := by
  decide +kernel

theorem nearby_inj : Function.Injective nearby := by
  have h : ∀ i j : Fin 12, nearby i = nearby j → i = j := by decide +kernel
  exact fun i j => h i j

end MO406199.Icosa.Golden

end

section

open scoped Quaternion

namespace MO406199.Icosa.Golden
noncomputable section

def q (i : Idx) := quat (code i)

theorem q_start : q 0 = 1 := by rw [q,start,quat_first]

theorem q_a (i : Idx) : q (nextA i) = q i * a.val := by
  rw [← quat_a]
  exact (quat_mul (steps i).1).symm

theorem q_b (i : Idx) : q (nextB i) = q i * b.val := by
  rw [← quat_b]
  exact (quat_mul (steps i).2).symm

theorem reached (i : Idx) : ∃ g : G, g.val.val = q i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases parents i with rfl | ⟨hlt,he⟩
    · exact ⟨1,q_start.symm⟩
    obtain ⟨g,hg⟩ := ih _ hlt
    cases h : (parent i).2
    · rw [h] at he
      refine ⟨g * genA,?_⟩
      change (g.val * a).val = q i
      rw [Metric.unitSphere.coe_mul,hg,← q_a]
      exact congrArg q he
    · rw [h] at he
      refine ⟨g * genB,?_⟩
      change (g.val * b).val = q i
      rw [Metric.unitSphere.coe_mul,hg,← q_b]
      exact congrArg q he

def element (i : Idx) : G := (reached i).choose

theorem coord (i : Idx) : (element i).val.val = q i := (reached i).choose_spec

theorem element_inj : Function.Injective element := by
  intro i j h
  apply code_inj
  apply quat_inj
  change q i = q j
  rw [← coord,h,coord]

theorem element_zero : element 0 = 1 :=
  Subtype.ext (Subtype.ext ((coord 0).trans q_start))

theorem closed (y : S) (hy : y ∈ ({a,b} : Set S)) (i : Idx) :
    ∃ j, (element j).val = (element i).val * y := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact ⟨nextA i,Subtype.ext (by rw [Metric.unitSphere.coe_mul,coord,coord,q_a])⟩
  · exact ⟨nextB i,Subtype.ext (by rw [Metric.unitSphere.coe_mul,coord,coord,q_b])⟩

theorem all_elements (x : S) (hx : x ∈ G) : ∃ i, (element i).val = x := by
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨0,by rw [element_zero]; rfl⟩
  | mul_right x _ y hy ih =>
    obtain ⟨i,rfl⟩ := ih
    exact closed y hy i
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i,rfl⟩ := ih
    let t := fun j => (closed y hy j).choose
    have ht (j : Idx) : (element (t j)).val = (element j).val * y :=
      (closed y hy j).choose_spec
    have hinj : Function.Injective t := by
      intro j k e
      apply element_inj
      apply Subtype.ext
      apply mul_right_cancel (b := y)
      rw [← ht,← ht,e]
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hinj i
    exact ⟨j,by rw [ht,mul_inv_cancel_right]⟩

def enumeration : Idx ≃ G := Equiv.ofBijective element ⟨element_inj,by
  intro g
  obtain ⟨i,h⟩ := all_elements g.val g.property
  exact ⟨i,Subtype.ext h⟩⟩

theorem order : Nat.card G = 120 :=
  (Nat.card_congr enumeration.symm).trans (Nat.card_fin 120)

def neighbor (i : Fin 12) : G := element (nearby i)

theorem neighbor_inj : Function.Injective neighbor := element_inj.comp nearby_inj

theorem range_neighbor (g : G) :
    g ∈ Set.range neighbor ↔ g.val.val.re = Real.goldenRatio / 2 := by
  obtain ⟨i,rfl⟩ := enumeration.surjective g
  change (∃ j, element (nearby j) = element i) ↔ (element i).val.val.re = _
  rw [coord,q,near_iff,neighbors]
  exact exists_congr fun _ => element_inj.eq_iff

theorem twelve : Nat.card {g : G // g.val.val.re = Real.goldenRatio / 2} = 12 := by
  have he : Set.range neighbor = {g : G | g.val.val.re = Real.goldenRatio / 2} :=
    Set.ext range_neighbor
  change Nat.card ↥({g : G | g.val.val.re = Real.goldenRatio / 2}) = _
  rw [← he,Nat.card_congr (Equiv.ofInjective neighbor neighbor_inj).symm,Nat.card_fin]

theorem others {g : G} (hg : g ≠ 1) (hn : g ∉ Set.range neighbor) :
    g.val.val.re ≤ 1/2 := by
  obtain ⟨i,rfl⟩ := enumeration.surjective g
  change (element i).val.val.re ≤ _
  rw [coord,q]
  rcases classify i with rfl | h | h
  · exact (hg element_zero).elim
  · obtain ⟨j,hj⟩ := (neighbors i).mp h
    exact (hn ⟨j,congrArg element hj⟩).elim
  exact low_re h

end
end MO406199.Icosa.Golden

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

def competitors : Finset G := by
  classical
  let _ := Fintype.ofFinite G
  exact Finset.univ.erase 1

theorem competitor {g : G} : g ∈ competitors ↔ g ≠ 1 := by
  classical
  simp [competitors]

theorem populated : competitors.Nonempty := by
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  exact ⟨g,competitor.mpr hg⟩

def weight (g : G) : ℝ := 1 - g.val.val.re

theorem positive {g : G} (hg : g ∈ competitors) : 0 < weight g := by
  unfold weight
  by_cases hn : g ∈ Set.range Golden.neighbor
  · rw [(Golden.range_neighbor g).mp hn]
    linarith [Real.goldenRatio_lt_two]
  linarith [Golden.others (competitor.mp hg) hn]

def gap (g : G) (v : ℍ) : ℝ := v.re - (g.val.val * v).re
def slope (g : G) (x : S) : ℝ := gap g x.val / weight g
def depth (x : S) : ℝ := competitors.inf' populated (fun g => slope g x)

theorem continuous_depth : Continuous depth := by
  apply Continuous.finset_inf'_apply (f := slope)
  intro g _
  exact ((continuous_re.comp continuous_subtype_val).sub
    (continuous_re.comp (continuous_const.mul continuous_subtype_val))).div_const _

theorem lower (x : S) {g : G} (h : g ∈ competitors) : depth x ≤ slope g x :=
  Finset.inf'_le _ h

theorem attain (x : S) : ∃ g ∈ competitors, depth x = slope g x :=
  Finset.exists_mem_eq_inf' populated _

theorem depth_one : depth 1 = 1 := by
  obtain ⟨g,hg,he⟩ := attain 1
  rw [he]
  change ((1 : ℍ).re - (g.val.val * (1 : ℍ)).re) / weight g = 1
  rw [mul_one]
  exact div_self (positive hg).ne'

def domain : Set S := {x | 0 ≤ depth x}
def wall : Set S := {x | depth x = 0}

theorem wall_sub : wall ⊆ domain := fun _ h => le_of_eq (Eq.symm h)

theorem gap_action (g : G) (x : S) :
    gap g x.val = x.val.re - (g • x : S).val.re := rfl

theorem mem_domain (x : S) :
    x ∈ domain ↔ ∀ g : G, (g • x : S).val.re ≤ x.val.re := by
  constructor
  · intro hx g
    by_cases h : g = 1
    · rw [h,one_smul]
    have hg := competitor.mpr h
    have hs : 0 ≤ slope g x := le_trans hx (lower _ hg)
    exact sub_nonneg.mp ((le_div_iff₀ (positive hg)).mp hs |>.trans' (zero_mul _).ge)
  intro hx
  obtain ⟨g,hg,he⟩ := attain x
  change 0 ≤ depth x
  rw [he,slope,gap_action]
  exact div_nonneg (sub_nonneg.mpr (hx g)) (positive hg).le

set_option synthInstance.maxHeartbeats 100000 in
theorem repr_exists (x : S) : ∃ y ∈ domain, projection y = projection x := by
  let _ := Fintype.ofFinite G
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ
    (fun g : G => (g • x : S).val.re) Finset.univ_nonempty
  refine ⟨g • x,(mem_domain _).mpr ?_,Quotient.sound
    (show g • x ∈ MulAction.orbit G x from ⟨g,rfl⟩)⟩
  intro h
  rw [← mul_smul h g x]
  exact hg _ (Finset.mem_univ _)

theorem same {x y : S} (hx : x ∈ domain) (hy : y ∈ domain)
    (he : projection x = projection y) : x = y ∨ y ∈ wall := by
  obtain ⟨g,rfl⟩ := (MulAction.mem_orbit_iff.mp
    (show x ∈ MulAction.orbit G y from Quotient.exact he))
  by_cases h : g = 1
  · left; rw [h,one_smul]
  right
  have hl := (mem_domain _).mp hx g⁻¹
  rw [inv_smul_smul] at hl
  apply le_antisymm _ hy
  apply (lower y (competitor.mpr h)).trans
  rw [slope,gap_action]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (positive (competitor.mpr h)).le

theorem center_unique {x : S} (hx : x ∈ domain) (he : projection x = projection 1) :
    x = 1 := by
  have h : (1 : S) ∈ domain := show 0 ≤ depth 1 by rw [depth_one]; norm_num
  exact (same hx h he).resolve_right (fun hw => one_ne_zero (depth_one.symm.trans hw))

def π (x : domain) : P := projection x.val

theorem quotient : IsQuotientMap π := by
  have hc : IsClosed domain := isClosed_le continuous_const continuous_depth
  let _ : CompactSpace domain := isCompact_iff_compactSpace.mp hc.isCompact
  have hp : Continuous π := covering.continuous.comp continuous_subtype_val
  apply hp.isClosedMap.isQuotientMap hp
  intro y
  obtain ⟨x,rfl⟩ := quotient_cover.surjective y
  obtain ⟨z,hz,he⟩ := repr_exists x
  exact ⟨⟨z,hz⟩,he⟩

abbrev punctured := ({projection 1}ᶜ : Set P)
abbrev lifted := π ⁻¹' punctured
abbrev down := punctured.restrictPreimage π

set_option synthInstance.maxHeartbeats 100000 in
theorem down_quotient : IsQuotientMap down :=
  quotient.restrictPreimage_isOpen isClosed_singleton.isOpen_compl

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

abbrev rep (x : lifted) : S := x.val.val

theorem rep_off (x : lifted) : rep x ≠ 1 := by
  intro h
  exact x.property (congrArg projection h)

theorem rep_depth (x : lifted) : 0 ≤ depth (rep x) := x.val.property

theorem cont_rep : Continuous rep := continuous_subtype_val.comp continuous_subtype_val

def amount (t : unitInterval) (x : lifted) := t.val * depth (rep x)

theorem amount_nonneg (t : unitInterval) (x : lifted) : 0 ≤ amount t x :=
  mul_nonneg t.property.1 (rep_depth x)

theorem amount_le (t : unitInterval) (x : lifted) : amount t x ≤ depth (rep x) :=
  mul_le_of_le_one_left (rep_depth x) t.property.2

def raw (t : unitInterval) (x : lifted) : ℍ := (rep x).val - amount t x • (1 : ℍ)

theorem raw_ne (t : unitInterval) (x : lifted) : raw t x ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  have he : (rep x).val = amount t x • (1 : ℍ) := e
  have hn : ‖(rep x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (rep x).property
  rw [he,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (amount_nonneg t x)] at hn
  apply rep_off x
  apply Subtype.ext
  rw [he,hn,one_smul]
  rfl

def slide (t : unitInterval) (x : lifted) : S :=
  ⟨‖raw t x‖⁻¹ • raw t x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖raw t x‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne t x))])⟩

theorem cont_slide : Continuous (fun p : unitInterval × lifted => slide p.1 p.2) := by
  have hr : Continuous (fun p : unitInterval × lifted => raw p.1 p.2) :=
    (continuous_subtype_val.comp (cont_rep.comp continuous_snd)).sub
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_depth.comp (cont_rep.comp continuous_snd))).smul continuous_const)
  exact ((hr.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (raw_ne p.1 p.2))).smul hr).subtype_mk _

theorem gap_raw (t : unitInterval) (x : lifted) (g : G) :
    gap g (raw t x) = gap g (rep x).val - amount t x * weight g := by
  simp only [raw,gap,weight,mul_sub,mul_smul_comm,mul_one,re_sub,re_smul,smul_eq_mul,re_one]
  ring

theorem gap_slide (t : unitInterval) (x : lifted) (g : G) :
    gap g (slide t x).val = ‖raw t x‖⁻¹ * gap g (raw t x) := by
  change gap g (‖raw t x‖⁻¹ • raw t x) = _
  rw [gap,mul_smul_comm,re_smul,re_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  rfl

theorem slide_mem (t : unitInterval) (x : lifted) : slide t x ∈ domain := by
  obtain ⟨g,hg,he⟩ := attain (slide t x)
  change 0 ≤ depth _
  rw [he,slope,gap_slide,gap_raw]
  apply div_nonneg _ (positive hg).le
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr ((le_div_iff₀ (positive hg)).mp
    ((amount_le t x).trans (lower _ hg)))

theorem slide_end (x : lifted) : slide 1 x ∈ wall := by
  obtain ⟨g,hg,he⟩ := attain (rep x)
  apply le_antisymm _ (slide_mem 1 x)
  apply (lower _ hg).trans
  have ha : amount 1 x * weight g = gap g (rep x).val := by
    change 1 * depth (rep x) * weight g = _
    rw [one_mul,he,slope,div_mul_cancel₀ _ (positive hg).ne']
  rw [slope,gap_slide,gap_raw,ha,sub_self,mul_zero,zero_div]

theorem slide_fixed {t : unitInterval} {x : lifted} (h : amount t x = 0) :
    slide t x = rep x := by
  have hn : ‖(rep x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (rep x).property
  apply Subtype.ext
  change ‖raw t x‖⁻¹ • raw t x = _
  rw [raw,h,zero_smul,sub_zero,hn,inv_one,one_smul]

theorem slide_off (t : unitInterval) (x : lifted) :
    projection (slide t x) ≠ projection 1 := by
  intro he
  have e := congrArg Subtype.val (center_unique (slide_mem t x) he)
  change ‖raw t x‖⁻¹ • raw t x = (1 : ℍ) at e
  have hr := congrArg (fun v : ℍ => ‖raw t x‖ • v) e
  simp only [smul_inv_smul₀ (norm_ne_zero_iff.mpr (raw_ne t x))] at hr
  have h : (rep x).val = (‖raw t x‖ + amount t x) • (1 : ℍ) := by
    rw [add_smul,← hr,raw,sub_add_cancel]
  have hn : ‖(rep x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (rep x).property
  rw [h,norm_smul,norm_one,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (amount_nonneg t x))] at hn
  apply rep_off x
  apply Subtype.ext
  rw [h,hn,one_smul]
  rfl

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

def skeleton := projection '' wall

theorem avoids : skeleton ⊆ punctured := by
  rintro _ ⟨x,hx,rfl⟩ h
  have he : x = 1 := center_unique (wall_sub hx) h
  subst x
  exact one_ne_zero (depth_one.symm.trans hx)

def onLift (t : unitInterval) (x : lifted) : punctured :=
  ⟨projection (slide t x),slide_off t x⟩

theorem cont_onLift :
    Continuous (fun p : unitInterval × lifted => onLift p.1 p.2) :=
  (covering.continuous.comp cont_slide).subtype_mk _

theorem fixed_wall (t : unitInterval) (x : lifted) (h : rep x ∈ wall) :
    onLift t x = down x := by
  have he : amount t x = 0 := mul_eq_zero_of_right _ h
  exact Subtype.ext (congrArg projection (slide_fixed he))

theorem consistent (t : unitInterval) (x y : lifted) (h : down x = down y) :
    onLift t x = onLift t y := by
  have he : projection (rep x) = projection (rep y) := congrArg Subtype.val h
  rcases same x.val.property y.val.property he with e | hy
  · have hxy : x = y := Subtype.ext (Subtype.ext e)
    rw [hxy]
  have hx : rep x ∈ wall := (same y.val.property x.val.property he.symm).elim
    (fun e => by change rep y = rep x at e; rwa [← e]) id
  rw [fixed_wall t x hx,fixed_wall t y hy,h]

def chooseRep (y : punctured) := (down_quotient.surjective y).choose

theorem choose_eq (y : punctured) : down (chooseRep y) = y :=
  (down_quotient.surjective y).choose_spec

def motion (t : unitInterval) (y : punctured) := onLift t (chooseRep y)

theorem motion_down (t : unitInterval) (x : lifted) :
    motion t (down x) = onLift t x :=
  consistent t _ _ (choose_eq _)

theorem cont_motion :
    Continuous (fun p : unitInterval × punctured => motion p.1 p.2) := by
  apply down_quotient.continuous_lift_prod_right
  simp only [motion_down]
  exact cont_onLift

theorem motion_zero (y : punctured) : motion 0 y = y := by
  obtain ⟨x,rfl⟩ := down_quotient.surjective y
  rw [motion_down]
  have he : amount 0 x = 0 := zero_mul _
  exact Subtype.ext (congrArg projection (slide_fixed he))

theorem motion_one (y : punctured) : (motion 1 y).val ∈ skeleton :=
  ⟨_,slide_end (chooseRep y),rfl⟩

theorem motion_wall (t : unitInterval) (y : punctured) (h : y.val ∈ skeleton) :
    motion t y = y := by
  obtain ⟨x,hx,he⟩ := h
  let z : lifted := ⟨⟨x,wall_sub hx⟩,avoids ⟨x,hx,rfl⟩⟩
  have hz : down z = y := Subtype.ext he
  exact (congrArg (motion t) hz.symm).trans
    ((motion_down t z).trans ((fixed_wall t z hx).trans hz))

def incl : C(skeleton,punctured) :=
  ⟨fun x => ⟨x.val,avoids x.property⟩,continuous_subtype_val.subtype_mk _⟩

def radial : C(punctured,skeleton) :=
  ⟨fun y => ⟨(motion 1 y).val,motion_one y⟩,
    (continuous_subtype_val.comp (cont_motion.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem radial_incl : radial.comp incl = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (congrArg (fun y : punctured => y.val) (motion_wall 1 (incl x) x.property))

theorem incl_radial : ContinuousMap.Homotopic (incl.comp radial) (ContinuousMap.id _) := by
  apply ContinuousMap.Homotopic.symm
  exact ⟨⟨⟨_,cont_motion⟩,motion_zero,fun _ => rfl⟩⟩

theorem puncture_iff : Acyclic punctured ↔ Acyclic skeleton := by
  constructor
  · exact Acyclic.of_retract incl radial (by rw [radial_incl])
  exact Acyclic.of_retract radial incl incl_radial

theorem reduce_to_skeleton (h : Acyclic skeleton) : type_of% @OMA.S_mo_406199.main :=
  reduce_to_acyclic (puncture_iff.mpr h)

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

open Golden

def cap (x : S) : Prop := ∀ i : Fin 12, gap (neighbor i) x.val ≥ 0

theorem in_cap {x : S} (h : x ∈ domain) : cap x := by
  intro i
  rw [gap_action]
  exact sub_nonneg.mpr ((mem_domain x).mp h _)

def plane (x : S) (c : Code) := 0 ≤ x.val.re - (quat c * x.val).re

theorem test_plane {x : S} (hx : cap x) (j : Fin 12) (c : Code)
    (hc : code (nearby j) = c) : plane x c := by
  have he : (neighbor j).val.val = quat c := (coord _).trans (congrArg quat hc)
  have h := hx j
  rw [gap,he] at h
  exact h

theorem boxes {t u v : ℝ}
    (h₁ : 0 ≤ t+u+v) (h₂ : 0 ≤ t-u-v)
    (h₃ : 0 ≤ t+u-v) (h₄ : 0 ≤ t-u+v) :
    0 ≤ t ∧ u^2 + v^2 ≤ t^2 := by
  constructor
  · linarith
  nlinarith only [mul_nonneg h₁ h₂,mul_nonneg h₃ h₄]

abbrev r (x : S) := (2 - Real.goldenRatio) * x.val.re
abbrev short := Real.goldenRatio - 1

theorem xy {x : S} (h : cap x) :
    0 ≤ r x ∧ (short * x.val.imI)^2 + x.val.imJ^2 ≤ (r x)^2 := by
  have h₀ := test_plane h 0 ⟨(0,1),(-1,1),(1,0),(0,0)⟩ rfl
  have h₂ := test_plane h 2 ⟨(0,1),(1,-1),(-1,0),(0,0)⟩ rfl
  have h₈ := test_plane h 8 ⟨(0,1),(-1,1),(-1,0),(0,0)⟩ rfl
  have h₁ := test_plane h 10 ⟨(0,1),(1,-1),(1,0),(0,0)⟩ rfl
  unfold plane at *
  rw [re_mul] at h₀ h₂ h₈ h₁
  norm_num [quat,value] at h₀ h₂ h₈ h₁
  unfold short r
  apply boxes <;> linarith only [h₀,h₂,h₈,h₁]

theorem yz {x : S} (h : cap x) :
    0 ≤ r x ∧ (short * x.val.imJ)^2 + x.val.imK^2 ≤ (r x)^2 := by
  have h₆ := test_plane h 6 ⟨(0,1),(0,0),(-1,1),(1,0)⟩ rfl
  have h₁ := test_plane h 1 ⟨(0,1),(0,0),(1,-1),(-1,0)⟩ rfl
  have h₉ := test_plane h 9 ⟨(0,1),(0,0),(-1,1),(-1,0)⟩ rfl
  have h₇ := test_plane h 7 ⟨(0,1),(0,0),(1,-1),(1,0)⟩ rfl
  unfold plane at *
  rw [re_mul] at h₆ h₁ h₉ h₇
  norm_num [quat,value] at h₆ h₁ h₉ h₇
  unfold short r
  apply boxes <;> linarith only [h₆,h₁,h₉,h₇]

theorem zx {x : S} (h : cap x) :
    0 ≤ r x ∧ (short * x.val.imK)^2 + x.val.imI^2 ≤ (r x)^2 := by
  have h₄ := test_plane h 4 ⟨(0,1),(1,0),(0,0),(-1,1)⟩ rfl
  have h₃ := test_plane h 3 ⟨(0,1),(-1,0),(0,0),(1,-1)⟩ rfl
  have h₅ := test_plane h 5 ⟨(0,1),(1,0),(0,0),(1,-1)⟩ rfl
  have h₁ := test_plane h 11 ⟨(0,1),(-1,0),(0,0),(-1,1)⟩ rfl
  unfold plane at *
  rw [re_mul] at h₄ h₃ h₅ h₁
  norm_num [quat,value] at h₄ h₃ h₅ h₁
  unfold short r
  apply boxes <;> linarith only [h₄,h₃,h₅,h₁]

theorem norm_formula (v : ℍ) :
    v.re^2 + v.imI^2 + v.imJ^2 + v.imK^2 = ‖v‖^2 := by
  have h := normSq_eq_norm_mul_self v
  rw [normSq_def'] at h
  linarith

theorem ratio : 9 * (2 - Real.goldenRatio)^2 < 1 + short^2 := by
  have h : 21/13 < Real.goldenRatio := by
    by_contra! he
    nlinarith [Real.goldenRatio_sq,Real.one_lt_goldenRatio]
  unfold short
  linarith [Real.goldenRatio_sq]

theorem angular {x : S} (h : cap x) : 0 ≤ x.val.re ∧ 3 < 4 * x.val.re^2 := by
  have hp := (xy h).1
  have hn := norm_formula x.val
  rw [mem_sphere_zero_iff_norm.mp x.property] at hn
  constructor
  · exact nonneg_of_mul_nonneg_right hp (sub_pos.mpr Real.goldenRatio_lt_two)
  have h₁ := (xy h).2
  have h₂ := (yz h).2
  have h₃ := (zx h).2
  unfold r at h₁ h₂ h₃
  have hu : (1+short^2) * (1-x.val.re^2) ≤
      3 * (2-Real.goldenRatio)^2 * x.val.re^2 := by
    linear_combination h₁ + h₂ + h₃ - (1+short^2) * hn
  by_contra! e
  have ht := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2-Real.goldenRatio)^2)
  nlinarith only [hu,ht,ratio,mul_le_mul_of_nonneg_left e
    (show 0 ≤ 1 + short^2 by positivity)]

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

open Golden

theorem real_bound (v : ℍ) : v.re^2 ≤ ‖v‖^2 := by
  nlinarith [norm_formula v]

theorem separation (x : S) (g : G) :
    (x.val.re + (g • x : S).val.re)^2 ≤ 2 + 2 * g.val.val.re := by
  have h := real_bound ((1 + g.val.val) * x.val)
  rw [norm_mul,mem_sphere_zero_iff_norm.mp x.property,mul_one,add_mul,one_mul,re_add] at h
  have hn := norm_formula g.val.val
  rw [mem_sphere_zero_iff_norm.mp g.val.property] at hn
  have he := norm_formula (1 + g.val.val)
  simp only [re_add,imI_add,imJ_add,imK_add,re_one,imI_one,imJ_one,imK_one,zero_add] at he
  change (x.val.re + (g.val.val * x.val).re)^2 ≤ _
  linarith

theorem strict_other {x : S} (h : cap x) {g : G} (hg : g ≠ 1)
    (hn : g ∉ Set.range neighbor) : 0 < gap g x.val := by
  obtain ⟨hp,ha⟩ := angular h
  rw [gap_action]
  by_contra! e
  have h₁ : 2 * x.val.re ≤ x.val.re + (g • x : S).val.re := by linarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  linarith [separation x g,others hg hn]

theorem domain_iff (x : S) : x ∈ domain ↔ cap x := by
  refine ⟨in_cap, fun h => (mem_domain x).mpr ?_⟩
  intro g
  by_cases hg : g = 1
  · rw [hg,one_smul]
  by_cases hn : g ∈ Set.range neighbor
  · obtain ⟨i,rfl⟩ := hn
    exact sub_nonneg.mp (h i)
  exact sub_nonneg.mp (strict_other h hg hn).le

def face (i : Fin 12) : Set S := {x | cap x ∧ gap (neighbor i) x.val = 0}

theorem neighbor_ne (i : Fin 12) : neighbor i ≠ 1 := by
  intro he
  have h := (range_neighbor _).mp (show neighbor i ∈ Set.range neighbor from ⟨i,rfl⟩)
  rw [he] at h
  change (1 : ℝ) = _ at h
  linarith [Real.goldenRatio_lt_two]

theorem wall_faces : wall = ⋃ i, face i := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro h
    have hx := in_cap (wall_sub h)
    obtain ⟨g,hg,he⟩ := attain x
    have hz : gap g x.val = 0 := by
      rw [slope] at he
      have hw : depth x = 0 := h
      rw [hw,eq_div_iff (positive hg).ne',zero_mul] at he
      exact he.symm
    have hn : g ∈ Set.range neighbor := by
      by_contra hn
      exact (strict_other hx (competitor.mp hg) hn).ne hz.symm
    obtain ⟨i,rfl⟩ := hn
    exact ⟨i,hx,hz⟩
  rintro ⟨i,hx,hi⟩
  apply le_antisymm _ ((domain_iff x).mpr hx)
  apply (lower x (competitor.mpr (neighbor_ne i))).trans
  rw [slope,hi,zero_div]

set_option synthInstance.maxHeartbeats 100000 in
theorem across {x : S} (hx : x ∈ domain) (g : G) :
    g • x ∈ domain ↔ gap g x.val = 0 := by
  rw [gap_action,sub_eq_zero]
  constructor
  · intro h
    have he := (mem_domain _).mp h g⁻¹
    rw [inv_smul_smul] at he
    exact le_antisymm he ((mem_domain _).mp hx g)
  intro h
  apply (mem_domain _).mpr
  intro k
  rw [← mul_smul k g x,← h]
  exact (mem_domain _).mp hx _

set_option synthInstance.maxHeartbeats 100000 in
theorem meet_neighbor {i j : Fin 12} (hne : i ≠ j) {x : S}
    (hi : x ∈ face i) (hj : x ∈ face j) :
    neighbor j * (neighbor i)⁻¹ ∈ Set.range neighbor := by
  have hx := (domain_iff x).mpr hi.1
  have hy := (across hx _).mpr hi.2
  have hz := (across hx _).mpr hj.2
  have hne' : neighbor j * (neighbor i)⁻¹ ≠ 1 :=
    fun h => hne (neighbor_inj (mul_inv_eq_one.mp h).symm)
  have h : (neighbor j * (neighbor i)⁻¹) • (neighbor i • x) ∈ domain := by
    rw [mul_smul,inv_smul_smul]
    exact hz
  by_contra hn
  exact (strict_other (in_cap hy) hne' hn).ne' ((across hy _).mp h)

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

open Golden

def mate (i : Fin 12) : Fin 12 := ![2,6,0,4,3,11,1,9,10,7,8,5] i
def chosen (i : Fin 6) : Fin 12 := ![0,1,3,5,7,8] i

theorem reps : ∀ i, ∃ j, i = chosen j ∨ i = mate (chosen j) := by decide +kernel

abbrev label (i : Fin 12) := code (nearby i)

theorem neighbor_coord (i : Fin 12) : (neighbor i).val.val = quat (label i) := coord _

set_option synthInstance.maxHeartbeats 100000 in
theorem mate_inverse (i : Fin 12) : neighbor (mate i) = (neighbor i)⁻¹ := by
  have h : ∀ j, prod (label j) (label (mate j)) = twice first := by decide +kernel
  refine eq_inv_of_mul_eq_one_right (a := neighbor i) (b := neighbor (mate i)) ?_
  apply Subtype.ext
  apply Subtype.ext
  change (neighbor i).val.val * (neighbor (mate i)).val.val = (1 : ℍ)
  rw [neighbor_coord,neighbor_coord]
  exact (quat_mul (h i)).trans quat_first

theorem paired (i : Fin 12) {x : S} (hx : x ∈ face i) :
    neighbor i • x ∈ face (mate i) := by
  have hd := (domain_iff x).mpr hx.1
  have hy := (across hd _).mpr hx.2
  refine ⟨in_cap hy,(across hy _).mp ?_⟩
  rwa [mate_inverse,inv_smul_smul]

theorem paired_image (i : Fin 12) : projection '' face i ⊆ projection '' face (mate i) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,paired i hx,Quotient.sound
    (show neighbor i • x ∈ MulAction.orbit G x from ⟨neighbor i,rfl⟩)⟩

theorem six : skeleton = ⋃ i : Fin 6, projection '' face (chosen i) := by
  rw [skeleton,wall_faces,Set.image_iUnion]
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro i
    obtain ⟨j,h | h⟩ := reps i
    · rw [h]
      exact Set.subset_iUnion (fun k => projection '' face (chosen k)) j
    rw [h]
    have e : ∀ k, mate (mate k) = k := by decide +kernel
    have h₁ := paired_image (mate (chosen j))
    rw [e] at h₁
    exact h₁.trans (Set.subset_iUnion (fun k => projection '' face (chosen k)) j)
  exact Set.iUnion_subset fun j => Set.subset_iUnion (fun k => projection '' face k) (chosen j)

def possible (i j : Fin 12) : Prop :=
  (prod (label i) (label j)).r = (0,2) ∨ (prod (label i) (label j)).r = (4,0)

instance (i j : Fin 12) : Decidable (possible i j) := by unfold possible; infer_instance

set_option maxRecDepth 4096 in
theorem excluded : ∀ i j, possible i j → ¬ possible i (mate j) := by decide +kernel

theorem real_prod (i j : Fin 12) :
    value (prod (label i) (label j)).r = 4 * (neighbor i * neighbor j).val.val.re := by
  change _ = 4 * ((neighbor i).val.val * (neighbor j).val.val).re
  rw [neighbor_coord,neighbor_coord]
  rw [re_mul]
  simp only [prod,value_sub,value_times,quat]
  ring

theorem active {x : S} (hx : x ∈ domain) {g : G} (hg : g • x ∈ domain) :
    g = 1 ∨ g ∈ Set.range neighbor := by
  by_cases h : g = 1
  · exact Or.inl h
  right
  by_contra hn
  exact (strict_other (in_cap hx) h hn).ne' ((across hx g).mp hg)

theorem possible_active {x : S} (hx : x ∈ domain) (i j : Fin 12)
    (h : (neighbor i * neighbor j) • x ∈ domain) : possible i j := by
  rcases active hx h with he | he
  · right
    apply value_inj
    rw [real_prod,he]
    change 4 * (1 : ℝ) = _
    norm_num [value]
  left
  apply value_inj
  rw [real_prod,(range_neighbor _).mp he]
  norm_num [value]
  ring

set_option synthInstance.maxHeartbeats 100000 in
theorem face_inj (i : Fin 12) : Set.InjOn projection (face i) := by
  intro x hx y hy he
  obtain ⟨g,rfl⟩ := (MulAction.mem_orbit_iff.mp
    (show x ∈ MulAction.orbit G y from Quotient.exact he))
  have h₁ := (domain_iff y).mpr hy.1
  have h₂ := (domain_iff _).mpr hx.1
  rcases active h₁ h₂ with rfl | ⟨j,rfl⟩
  · rw [one_smul]
  exfalso
  apply excluded i j (possible_active h₁ i j ?_) (possible_active h₂ i (mate j) ?_)
  · rw [mul_smul]
    exact (across h₂ _).mpr hx.2
  rw [mate_inverse,mul_smul,inv_smul_smul]
  exact (across h₁ _).mpr hy.2

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

open Golden

def region (F : Set G) : Set S := {x | x ∈ domain ∧ ∀ g ∈ F, gap g x.val = 0}

theorem region_face (i : Fin 12) : region {neighbor i} = face i := by
  ext x
  simp [region,domain_iff,face]

theorem region_closed (F : Set G) : IsClosed (region F) := by
  have he : region F = domain ∩ ⋂ g ∈ F, {x : S | gap g x.val = 0} := by
    ext x
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  apply IsClosed.inter (isClosed_le continuous_const continuous_depth)
  refine isClosed_iInter fun g => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_re.comp continuous_subtype_val).sub
    (continuous_re.comp (continuous_const.mul continuous_subtype_val))) continuous_const

theorem region_positive {x : S} (h : x ∈ domain) : 0 < x.val.re := by
  obtain ⟨hp,ha⟩ := angular (in_cap h)
  exact lt_of_le_of_ne hp (fun he => by rw [← he] at ha; norm_num at ha)

def unit (v : ℍ) (h : v ≠ 0) : S :=
  ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩

theorem gap_unit (g : G) (v : ℍ) (h : v ≠ 0) :
    gap g (unit v h).val = ‖v‖⁻¹ * gap g v := by
  change gap g (‖v‖⁻¹ • v) = _
  rw [gap,mul_smul_comm,re_smul,re_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  rfl

theorem unit_mem {F : Set G} (v : ℍ) (h : v ≠ 0)
    (h₁ : ∀ g, 0 ≤ gap g v) (h₂ : ∀ g ∈ F, gap g v = 0) : unit v h ∈ region F := by
  constructor
  · apply (mem_domain _).mpr
    intro g
    apply sub_nonneg.mp
    rw [← gap_action,gap_unit]
    exact mul_nonneg (by positivity) (h₁ g)
  intro g hg
  rw [gap_unit,h₂ g hg,mul_zero]

variable {F : Set G}

def mix (x y : region F) (t : unitInterval) : ℍ :=
  (1 - t.val) • x.val.val + t.val • y.val.val

theorem mix_ne (x y : region F) (t : unitInterval) : mix x y t ≠ 0 := by
  have hx := region_positive x.property.1
  have hy := region_positive y.property.1
  have hp : 0 < (mix x y t).re := by
    rw [mix,re_add,re_smul,re_smul,smul_eq_mul,smul_eq_mul]
    rcases lt_or_eq_of_le t.property.2 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hx) (mul_nonneg t.property.1 hy.le)
    rw [h,sub_self,zero_mul,zero_add,one_mul]
    exact hy
  intro h
  rw [h,re_zero] at hp
  exact lt_irrefl _ hp

theorem gap_mix (g : G) (x y : region F) (t : unitInterval) :
    gap g (mix x y t) = (1-t.val) * gap g x.val.val + t.val * gap g y.val.val := by
  simp only [gap,mix,mul_add,mul_smul_comm,re_add,re_smul,smul_eq_mul]
  ring

def segment (x y : region F) (t : unitInterval) : region F :=
  ⟨unit (mix x y t) (mix_ne x y t),unit_mem _ _ (by
    intro g
    rw [gap_mix,gap_action,gap_action]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr ((mem_domain _).mp x.property.1 g)))
      (mul_nonneg t.property.1 (sub_nonneg.mpr ((mem_domain _).mp y.property.1 g)))) (by
    intro g hg
    rw [gap_mix,x.property.2 g hg,y.property.2 g hg,mul_zero,mul_zero,add_zero])⟩

theorem segment_cont (y : region F) :
    Continuous (fun z : unitInterval × region F => segment z.2 y z.1) := by
  have ht : Continuous (fun z : unitInterval × region F => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun z : unitInterval × region F => mix z.2 y z.1) :=
    ((continuous_const.sub ht).smul (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).add (ht.smul continuous_const)
  exact (((hu.norm.inv₀ (fun p => norm_ne_zero_iff.mpr
    (mix_ne p.2 y p.1))).smul hu).subtype_mk _).subtype_mk _

theorem contract_region (y : region F) : ContractibleSpace (region F) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨y,⟨⟨⟨_,segment_cont y⟩,?_,?_⟩⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change ‖mix x y 0‖⁻¹ • mix x y 0 = x.val.val
    simp [mix,mem_sphere_zero_iff_norm.mp x.val.property]
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change ‖mix x y 1‖⁻¹ • mix x y 1 = y.val.val
  simp [mix,mem_sphere_zero_iff_norm.mp y.val.property]

set_option synthInstance.maxHeartbeats 100000 in
def face_homeo (i : Fin 12) : face i ≃ₜ (projection '' face i) := by
  have hc : IsClosed (face i) := region_face i ▸ region_closed {neighbor i}
  let _ : CompactSpace (face i) := isCompact_iff_compactSpace.mp hc.isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn projection _ (face_inj i))
    ((covering.continuous.comp continuous_subtype_val).subtype_mk _)

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

open Golden

def Clique (F : Finset G) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, g ≠ h → g * h⁻¹ ∈ Set.range neighbor

def summit (F : Finset G) : ℍ := ∑ h ∈ F, (h⁻¹ : G).val.val

abbrev rho := Real.goldenRatio / 2

theorem rho_bounds : 1/2 < rho ∧ rho < 1 := by
  unfold rho
  constructor <;> linarith [Real.one_lt_goldenRatio,Real.goldenRatio_lt_two]

theorem score (F : Finset G) (g : G) :
    (g.val.val * summit F).re = ∑ h ∈ F, (g * h⁻¹).val.val.re := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [summit,Finset.sum_empty,mul_zero,re_zero]
  | @insert h F hF ih =>
    unfold summit at *
    rw [Finset.sum_insert hF,Finset.sum_insert hF,mul_add,re_add,ih]
    rfl

variable {F : Finset G}

theorem top_score (hc : Clique F) {g : G} (hg : g ∈ F) :
    (g.val.val * summit F).re = F.card * rho + (1-rho) := by
  classical
  rw [score]
  have he (h : G) (hh : h ∈ F) :
      (g * h⁻¹).val.val.re = rho + if h = g then 1-rho else 0 := by
    split
    next e =>
      rw [e,mul_inv_cancel]
      change (1 : ℝ) = _
      ring
    next e =>
      rw [add_zero]
      exact (range_neighbor _).mp (hc g hg h hh (Ne.symm e))
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_ite_eq',if_pos hg]

theorem lower_score {g : G} (hg : g ∉ F) :
    (g.val.val * summit F).re ≤ F.card * rho := by
  rw [score,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro h hh
  have hn : g * h⁻¹ ≠ 1 := fun e => hg ((mul_inv_eq_one.mp e).symm ▸ hh)
  by_cases he : g * h⁻¹ ∈ Set.range neighbor
  · exact ((range_neighbor _).mp he).le
  exact (others hn he).trans rho_bounds.1.le

theorem summit_class (hc : Clique F) (ho : 1 ∈ F) (g : G) :
    (g ∈ F → gap g (summit F) = 0) ∧ (g ∉ F → 0 < gap g (summit F)) := by
  have h := top_score hc ho
  change ((1 : ℍ) * _).re = _ at h
  rw [one_mul] at h
  rw [gap,h]
  constructor
  · intro hg
    rw [top_score hc hg,sub_self]
  intro hg
  linarith [lower_score hg,rho_bounds.2]

theorem summit_ne (hc : Clique F) (ho : 1 ∈ F) : summit F ≠ 0 := by
  intro h
  have he := top_score hc ho
  rw [h,mul_zero,re_zero] at he
  have hp : 0 ≤ rho := le_trans (by norm_num) rho_bounds.1.le
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) hp,rho_bounds.2]

theorem realizes (hc : Clique F) (ho : 1 ∈ F) :
    ∃ x : S, x ∈ region F ∧ ∀ g ∉ F, 0 < gap g x.val := by
  refine ⟨unit _ (summit_ne hc ho),unit_mem _ _ ?_ (fun g hg => (summit_class hc ho g).1 hg),?_⟩
  · intro g
    by_cases hg : g ∈ F
    · exact ((summit_class hc ho g).1 hg).ge
    exact ((summit_class hc ho g).2 hg).le
  intro g hg
  rw [gap_unit]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (summit_ne hc ho))) ((summit_class hc ho g).2 hg)

set_option synthInstance.maxHeartbeats 100000 in
theorem intersection_iff (ho : 1 ∈ F) : (region F).Nonempty ↔ Clique F := by
  constructor
  · rintro ⟨x,hx,he⟩ g hg h hh hn
    have hh' := (across hx h).mpr (he h hh)
    have hk : (g * h⁻¹) • (h • x) ∈ domain := by
      rw [mul_smul,inv_smul_smul]
      exact (across hx g).mpr (he g hg)
    exact (active hh' hk).resolve_left (fun e => hn (mul_inv_eq_one.mp e))
  intro hc
  obtain ⟨x,hx,_⟩ := realizes hc ho
  exact ⟨x,hx⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem face_contractible (i : Fin 12) : ContractibleSpace (face i) := by
  classical
  let F : Finset G := {1,neighbor i}
  have hc : Clique F := by
    intro g hg h hh hn
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
    · exact (hn rfl).elim
    · exact ⟨mate i,by rw [mate_inverse,one_mul]⟩
    · exact ⟨i,by rw [inv_one,mul_one]⟩
    exact (hn rfl).elim
  obtain ⟨x,hx,_⟩ := realizes hc (Finset.mem_insert_self _ _)
  rw [← region_face]
  apply contract_region
  exact ⟨x,hx.1,fun g hg => hx.2 g (by
    rw [Set.mem_singleton_iff.mp hg]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem projected_contractible (i : Fin 12) :
    ContractibleSpace (projection '' face i) :=
  (face_homeo i).contractibleSpace_iff.mp (face_contractible i)

end
end MO406199.Icosa.Cell

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

open FreeAbelianGroup Metric

variable {X : TopCat.{0}} {n : ℕ} {I : Type} [Fintype I]

abbrev inc (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def carried (U : Set X) (n : ℕ) : AddSubgroup (Cn X n) :=
  ((chains.map (inc U)).f n).hom.toAddMonoidHom.range

theorem carried_gen {U : Set X} (hu : IsOpen U) (x : Sx X n) (c : R)
    (h : ∀ t, param x t ∈ U) : gen x c ∈ carried U n := by
  have ha : IsOpenEmbedding (inc U) := hu.isOpenEmbedding_subtypeVal
  obtain ⟨y,hy⟩ := (supported (inc U) ha n x).mpr (fun t => ⟨⟨_,h t⟩,rfl⟩)
  exact ⟨gen y c,by rw [← hy,gen_image]; rfl⟩

def grouped (V : I → Set X) (n : ℕ) : AddSubgroup (Cn X n) where
  carrier := {z | ∃ w : I → Cn X n, (∀ i, w i ∈ carried (V i) n) ∧ ∑ i, w i = z}
  zero_mem' := ⟨fun _ => 0,fun _ => zero_mem _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨fun i => u i + v i,fun i => add_mem (hu i) (hv i),Finset.sum_add_distrib⟩
  neg_mem' := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨fun i => -u i,fun i => neg_mem (hu i),Finset.sum_neg_distrib u⟩

theorem carried_grouped (V : I → Set X) (i : I) : carried (V i) n ≤ grouped V n := by
  classical
  intro z hz
  refine ⟨fun j => if i = j then z else 0,fun j => ?_,by simp⟩
  by_cases e : i = j
  · subst j; simpa using hz
  simp [e]

variable (V : I → Set X)

def allowed (x : Sx X n) (c : R) : AddSubgroup (A (D (n+1)) (n+1)) where
  carrier := {z | realize x z c ∈ grouped V n}
  zero_mem' := by
    change realize x 0 c ∈ grouped V n
    rw [map_zero]
    exact zero_mem _
  add_mem' := by
    intro z w hz hw
    change realize x (z+w) c ∈ grouped V n
    rw [map_add]
    exact (grouped V n).add_mem hz hw
  neg_mem' := by
    intro z hz
    change realize x (-z) c ∈ grouped V n
    rw [map_neg]
    exact (grouped V n).neg_mem hz

theorem eventually_grouped (ho : ∀ i, IsOpen (V i)) (hc : ∀ y, ∃ i, y ∈ V i)
    (x : Sx X n) (c : R) :
    ∀ᶠ k : ℕ in atTop, ((chainSd X).f n)^[k] (gen x c) ∈ grouped V n := by
  let W (i : I) := param x ⁻¹' V i
  have hw : ∀ i, IsOpen (W i) := fun i => (ho i).preimage (param x).continuous
  have hu : Set.univ ⊆ ⋃ i, W i := fun t _ => Set.mem_iUnion.mpr (hc (param x t))
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hw hu
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (factor_bounds n).1 (factor_bounds n).2
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  rw [← realize_id x, iterate_realize]
  apply repeat_bound zero_le_one _ (initial_bound _) k (allowed V x c)
  intro v hv
  obtain ⟨i,hi⟩ := h (blend v stdSimplex.barycenter) (Set.mem_univ _)
  change realize x (of v) c ∈ grouped V n
  rw [realize_of]
  apply carried_grouped V i
  apply carried_gen (ho i)
  intro t
  exact hi (mem_ball.mpr ((blend_diam v hv t _).trans_lt (by rwa [mul_one])))

def eventualGroup (n : ℕ) : AddSubgroup (Cn X n) where
  carrier := {z | ∀ᶠ k : ℕ in atTop, ((chainSd X).f n)^[k] z ∈ grouped V n}
  zero_mem' := by
    apply Eventually.of_forall
    intro k
    rw [Function.iterate_fixed (show (chainSd X).f n 0 = 0 by rw [map_zero]) k]
    exact zero_mem _
  add_mem' := by
    intro z y hz hy
    filter_upwards [hz,hy] with k h₁ h₂
    have e : ((chainSd X).f n)^[k] (z+y) =
        ((chainSd X).f n)^[k] z + ((chainSd X).f n)^[k] y := by
      clear h₁ h₂
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih,map_add,
          Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [e]
    exact add_mem h₁ h₂
  neg_mem' := by
    intro z hz
    filter_upwards [hz] with k h₁
    have e : ((chainSd X).f n)^[k] (-z) = -((chainSd X).f n)^[k] z := by
      clear h₁
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih,map_neg,Function.iterate_succ_apply']
    rw [e]
    exact neg_mem h₁

theorem finiteCover (ho : ∀ i, IsOpen (V i)) (hc : ∀ y, ∃ i, y ∈ V i)
    (z : Cn X (n+1)) (hz : (chains.obj X).d (n+1) n z = 0) :
    ∃ t, z - (chains.obj X).d (n+2) (n+1) t ∈ grouped V (n+1) := by
  let B : Submodule ℤ (Cn X (n+1)) :=
    { carrier := (eventualGroup V (n+1) : Set (Cn X (n+1)))
      zero_mem' := (eventualGroup V (n+1)).zero_mem
      add_mem' := (eventualGroup V (n+1)).add_mem
      smul_mem' := by
        intro c w hw
        have he := @Int.cast_smul_eq_zsmul ℤ _ _ _ (Cn X (n+1)).isModule c w
        rw [Int.cast_id] at he
        rw [he]
        exact (eventualGroup V (n+1)).zsmul_mem hw c }
  have h : ∀ᶠ k : ℕ in atTop, ((chainSd X).f (n+1))^[k] z ∈ grouped V (n+1) :=
    eventually_all (Y := X) (n+1) B (fun x c => eventually_grouped V ho hc x c) z
  obtain ⟨k,hk⟩ := h.exists
  clear h
  induction k generalizing z with
  | zero => exact ⟨0,by rw [map_zero,sub_zero]; exact hk⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih ((chainSd X).f (n+1) z) (by rw [move,hz,map_zero]) hk
    have e := (homSd X).comm (n+1)
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at e
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) z
    change z = (homSd X).hom n (n+1) ((chains.obj X).d (n+1) n z) +
      (chains.obj X).d (n+2) (n+1) ((homSd X).hom (n+1) (n+2) z) +
      (chainSd X).f (n+1) z at eq
    rw [hz,map_zero,zero_add] at eq
    refine ⟨(homSd X).hom (n+1) (n+2) z + t,?_⟩
    rw [map_add,← sub_sub,sub_eq_of_eq_add' eq]
    exact ht

end
end MO406199.MV.Bary

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section
open Golden

abbrev liftSk := projection ⁻¹' skeleton
abbrev projSk : liftSk → skeleton := skeleton.restrictPreimage projection

def rate (g : G) (v : ℍ) := (g.val.val * v).re

def Cut (F : Finset G) (v : ℍ) := ∀ g ∈ F, ∀ h ∉ F, rate h v < rate g v

def star (F : Finset G) : Set liftSk := {x | Cut F x.val.val}

def view (F : Finset G) : Set skeleton := projSk '' star F

theorem star_open (F : Finset G) : IsOpen (star F) := by
  have hc (g : G) : Continuous (fun x : liftSk => rate g x.val.val) :=
    continuous_re.comp (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))
  have e : star F = ⋂ g ∈ F, ⋂ h ∈ {k : G | k ∉ F},
      {x : liftSk | rate h x.val.val < rate g x.val.val} := by
    ext x
    simp only [star,Cut,Set.mem_ofPred_eq,Set.mem_iInter]
  rw [e]
  exact isOpen_biInter_finset fun g _ => (Set.toFinite _).isOpen_biInter fun h _ =>
    isOpen_lt (hc h) (hc g)

theorem proj_open : IsOpenMap projSk := covering.isOpenMap.restrictPreimage skeleton

theorem view_open (F : Finset G) : IsOpen (view F) := proj_open _ (star_open F)

variable {F H : Finset G} {v : ℍ}

theorem ordered (a : Cut F v) (b : Cut H v) : F ⊆ H ∨ H ⊆ F := by
  by_contra! h
  obtain ⟨g,hg,hg'⟩ := Finset.not_subset.mp h.1
  obtain ⟨k,hk,hk'⟩ := Finset.not_subset.mp h.2
  exact (a g hg k hk').not_ge (b k hk g hg').le

theorem nested (a : Cut F v) (b : Cut H v) (h : F.card ≤ H.card) : F ⊆ H :=
  (ordered a b).elim id fun e => (Finset.eq_of_subset_of_card_le e h).symm.subset

def shift (F : Finset G) (k : G) := F.map (Equiv.mulRight k).toEmbedding

set_option synthInstance.maxHeartbeats 100000 in
theorem shifted (g k : G) : g * k ∈ shift F k ↔ g ∈ F := by
  exact Finset.mem_map' (Equiv.mulRight k).toEmbedding

theorem shift_card (F : Finset G) (k : G) : (shift F k).card = F.card :=
  Finset.card_map _

set_option synthInstance.maxHeartbeats 100000 in
theorem shift_twice (F : Finset G) (g h : G) :
    shift (shift F g) h = shift F (g*h) := by
  ext x
  obtain ⟨y,rfl⟩ := (Equiv.mulRight (g*h)).surjective x
  change y * (g*h) ∈ _ ↔ y * (g*h) ∈ _
  rw [shifted,← mul_assoc,shifted,shifted]

set_option synthInstance.maxHeartbeats 100000 in
theorem cut_shift (x : S) (k : G) : Cut F (k • x : S).val ↔ Cut (shift F k) x.val := by
  have e (g : G) : rate g (k • x : S).val = rate (g*k) x.val :=
    congrArg (fun y : S => y.val.re) (mul_smul g k x).symm
  constructor
  · intro a g hg h hh
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨w,hw⟩ := (Equiv.mulRight k).surjective h
    change w*k = h at hw
    subst h
    change rate (w*k) x.val < rate (u*k) x.val
    rw [← e,← e]
    exact a u ‹u ∈ F› w (mt (shifted w k).mpr hh)
  intro a g hg h hh
  rw [e,e]
  exact a _ ((shifted g k).mpr hg) _ (mt (shifted h k).mp hh)

theorem orbit_proj (x : S) (g : G) : projection (g • x) = projection x :=
  Quotient.sound (show g • x ∈ MulAction.orbit G x from ⟨g,rfl⟩)

set_option synthInstance.maxHeartbeats 100000 in
theorem top_iff (x : S) (g : G) :
    g • x ∈ domain ↔ ∀ h : G, rate h x.val ≤ rate g x.val := by
  rw [mem_domain]
  constructor
  · intro e h
    have hh := e (h*g⁻¹)
    rw [mul_smul,inv_smul_smul] at hh
    exact hh
  intro e h
  rw [← mul_smul h g x]
  exact e _

def Twin (x : S) := ∃ g h : G, g ≠ h ∧ g • x ∈ domain ∧ h • x ∈ domain

set_option synthInstance.maxHeartbeats 100000 in
theorem twin_iff (x : S) : Twin x ↔ projection x ∈ skeleton := by
  constructor
  · rintro ⟨g,h,hn,hg,hh⟩
    have he : (h*g⁻¹) • (g • x) ∈ domain := by rw [mul_smul,inv_smul_smul]; exact hh
    obtain ⟨i,hi⟩ := (active hg he).resolve_left (fun e => hn (mul_inv_eq_one.mp e).symm)
    refine ⟨_,?_,orbit_proj x g⟩
    rw [wall_faces]
    exact Set.mem_iUnion.mpr ⟨i,in_cap hg,(across hg _).mp (hi.symm ▸ he)⟩
  rintro ⟨y,hy,he⟩
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp (show y ∈ MulAction.orbit G x from Quotient.exact he)
  have hd := wall_sub hy
  rw [wall_faces] at hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  refine ⟨neighbor i * g,g,fun h => neighbor_ne i (mul_right_cancel (h.trans
    (one_mul g).symm)),?_,hd⟩
  rw [mul_smul]
  exact (across hd _).mpr hi.2

set_option synthInstance.maxHeartbeats 100000 in
theorem maxima (x : liftSk) :
    ∃ F : Finset G, 1 < F.card ∧ Clique F ∧ x ∈ star F := by
  classical
  let _ := Fintype.ofFinite G
  let F := Finset.univ.filter (fun g : G => g • x.val ∈ domain)
  have e (g : G) : g ∈ F ↔ g • x.val ∈ domain := by simp [F]
  obtain ⟨g,h,hn,hg,hh⟩ := (twin_iff x.val).mpr x.property
  refine ⟨F,Finset.one_lt_card.mpr ⟨g,(e _).mpr hg,h,(e _).mpr hh,hn⟩,?_,?_⟩
  · intro i hi j hj hij
    have ht : (i*j⁻¹) • (j • x.val) ∈ domain := by
      rw [mul_smul,inv_smul_smul]
      exact (e _).mp hi
    exact (active ((e _).mp hj) ht).resolve_left (fun a => hij (mul_inv_eq_one.mp a))
  intro i hi j hj
  have ht := (top_iff _ _).mp ((e _).mp hi)
  exact lt_of_not_ge fun hji => hj ((e _).mpr ((top_iff _ _).mpr fun k => (ht k).trans hji))

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section
open Golden

variable {F H K : Finset G} {u v : ℍ}

theorem subClique (hk : Clique K) (h : F ⊆ K) : Clique F :=
  fun g hg j hj => hk g (h hg) j (h hj)

theorem rate_add (g : G) (u v : ℍ) : rate g (u+v) = rate g u + rate g v := by
  rw [rate,mul_add,re_add]; rfl

theorem rate_scale (g : G) (c : ℝ) (u : ℍ) : rate g (c • u) = c * rate g u := by
  rw [rate,mul_smul_comm,re_smul,smul_eq_mul]; rfl

def High (g : G) (v : ℍ) := (∀ h, rate h v ≤ rate g v) ∧ 0 < rate g v

theorem High.ne {g : G} (h : High g v) : v ≠ 0 := by
  intro e
  have hp := h.2
  rw [e,rate,mul_zero,re_zero] at hp
  exact lt_irrefl _ hp

theorem High.add {g : G} (a : High g u) (b : High g v) : High g (u+v) := by
  constructor
  · intro h
    rw [rate_add,rate_add]
    exact add_le_add (a.1 h) (b.1 h)
  rw [rate_add]
  exact add_pos a.2 b.2

theorem High.unit_mem {g : G} (a : High g v) (hv : v ≠ 0) : g • unit v hv ∈ domain := by
  apply (top_iff _ _).mpr
  intro h
  change rate h (‖v‖⁻¹ • v) ≤ rate g (‖v‖⁻¹ • v)
  rw [rate_scale,rate_scale]
  exact mul_le_mul_of_nonneg_left (a.1 h) (by positivity)

theorem Cut.normed (c : Cut F v) (hv : v ≠ 0) : Cut F (unit v hv).val := by
  intro g hg h hh
  change rate h (‖v‖⁻¹ • v) < rate g (‖v‖⁻¹ • v)
  rw [rate_scale,rate_scale]
  exact mul_lt_mul_of_pos_left (c _ hg _ hh) (inv_pos.mpr (norm_pos_iff.mpr hv))

theorem high_summit (hc : Clique F) {g : G} (hg : g ∈ F) : High g (summit F) := by
  unfold High rate
  rw [top_score hc hg]
  constructor
  · intro h
    by_cases hh : h ∈ F
    · exact (top_score hc hh).le
    linarith [lower_score hh,rho_bounds.2]
  have hp : 0 ≤ rho := le_trans (by norm_num) rho_bounds.1.le
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) hp,rho_bounds.2]

theorem strong (hc : Clique F) : Cut F (summit F) := by
  intro g hg h hh
  unfold rate
  rw [top_score hc hg]
  linarith [lower_score hh,rho_bounds.2]

theorem weak (hk : Clique K) (hf : F ⊆ K) (hh : H ⊆ K) (ord : F ⊆ H ∨ H ⊆ F)
    {g h : G} (hg : g ∈ F) (hn : h ∉ F) : rate h (summit H) ≤ rate g (summit H) := by
  have hc := subClique hk hh
  by_cases a : g ∈ H
  · exact (high_summit hc a).1 h
  have b := ord.resolve_left (fun e => a (e hg))
  apply (lower_score (mt (@b h) hn)).trans
  unfold rate
  rw [score,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  exact ((range_neighbor _).mp (hk g (hf hg) j (hh hj) (fun e => a (e.symm ▸ hj)))).ge

def flagSet (F H K : Finset G) := star F ∩ star H ∩ star K

theorem flag_point (hf : 1 < F.card) (a : F ⊆ H) (b : H ⊆ K) (hc : Clique K) :
    ∃ x : flagSet F H K, ∀ g ∈ F, High g x.val.val.val := by
  let v := summit F + summit H + summit K
  have d := a.trans b
  have cf := subClique hc d
  have ch := subClique hc b
  have top (g) (hg : g ∈ F) : High g v :=
    ((high_summit cf hg).add (high_summit ch (a hg))).add (high_summit hc (d hg))
  obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp hf
  have hv := (top i hi).ne
  have ht : Twin (unit v hv) :=
    ⟨i,j,hn,(top i hi).unit_mem hv,(top j hj).unit_mem hv⟩
  let x : liftSk := ⟨unit v hv,(twin_iff _).mp ht⟩
  have f : Cut F v := by
    intro g hg h hh
    simp only [v,rate_add]
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (strong cf _ hg _ hh)
      (weak hc d b (.inl a) hg hh)) (weak hc d (Finset.Subset.refl K) (.inl d) hg hh)
  have m : Cut H v := by
    intro g hg h hh
    simp only [v,rate_add]
    exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (weak hc b d (.inr a) hg hh)
      (strong ch _ hg _ hh)) (weak hc b (Finset.Subset.refl K) (.inl b) hg hh)
  have l : Cut K v := by
    intro g hg h hh
    simp only [v,rate_add]
    exact add_lt_add_of_le_of_lt (add_le_add
      (weak hc (Finset.Subset.refl K) d (.inr d) hg hh)
      (weak hc (Finset.Subset.refl K) b (.inr b) hg hh)) (strong hc _ hg _ hh)
  refine ⟨⟨x,⟨f.normed hv,m.normed hv⟩,l.normed hv⟩,fun g hg => ?_⟩
  have hd := (top g hg).unit_mem hv
  exact ⟨(top_iff _ _).mp hd,region_positive hd⟩

end
end MO406199.Icosa.Cell

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section
open Preadditive

variable {X Y : TopCat.{0}} {n : ℕ}

abbrev bdry (X : TopCat.{0}) (n : ℕ) := (chains.obj X).d (n+1) n

def aug (X : TopCat.{0}) : Cn X 0 ⟶ R :=
  Limits.Sigma.desc (fun _ : Sx X 0 => 𝟙 R)

theorem gen_aug (x : Sx X 0) : gen x ≫ aug X = 𝟙 R := Limits.Sigma.ι_desc _ _

theorem aug_natural (f : Y ⟶ X) : (chains.map f).f 0 ≫ aug X = aug Y := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj Y) (R := R) (n := 0)
  intro x
  erw [← Category.assoc,SSet.ι_chainComplexMap_f,gen_aug,gen_aug]

theorem aug_bdry (z : Cn X 1) : aug X (bdry X 0 z) = 0 := by
  have he : bdry X 0 ≫ aug X = 0 := by
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := R) (n := 1)
    intro x
    erw [← Category.assoc,SSet.ιChainComplex_d]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_zsmul]
    erw [Preadditive.add_comp,Preadditive.neg_comp,gen_aug,gen_aug,add_neg_cancel,Limits.comp_zero]
  rw [← ModuleCat.comp_apply,he]
  rfl

def pt (p : X) : Sx X 0 :=
  (X.toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ p)

theorem const_map (p : X) :
    (chains.map (TopCat.ofHom (ContinuousMap.const X p))).f 0 = aug X ≫ gen (pt p) := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := R) (n := 0)
  intro x
  erw [SSet.ι_chainComplexMap_f,← Category.assoc,gen_aug,Category.id_comp]
  rfl

theorem aug_fill [ContractibleSpace X] (z : Cn X 0) (hz : aug X z = 0) :
    ∃ t, bdry X 0 t = z := by
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic X
  have ht : TopCat.Homotopy (𝟙 X) (TopCat.ofHom (ContinuousMap.const X p)) := H
  have h := ht.singularChainComplexFunctorObjMap R
  rw [CategoryTheory.Functor.map_id] at h
  have he := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex,zero_add,Homotopy.prevD_chainComplex] at he
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) z
  change z = bdry X 0 (h.hom 0 1 z) +
    (chains.map (TopCat.ofHom (ContinuousMap.const X p))).f 0 z at eq
  rw [const_map,ModuleCat.comp_apply,hz,map_zero,add_zero] at eq
  exact ⟨_,eq.symm⟩

theorem carried_d {U : Set X} {z : Cn X (n+1)} (h : z ∈ carried U (n+1)) :
    bdry X n z ∈ carried U n := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨bdry (TopCat.of U) n w,(move (chains.map (inc U)) _ _ w).symm⟩

theorem carried_mono {U V : Set X} (h : U ⊆ V) : carried U n ≤ carried V n := by
  let f : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom ⟨Set.inclusion h,continuous_inclusion h⟩
  have he : f ≫ inc V = inc U := rfl
  rintro _ ⟨w,rfl⟩
  refine ⟨(chains.map f).f n w,?_⟩
  change (chains.map (inc V)).f n ((chains.map f).f n w) = (chains.map (inc U)).f n w
  rw [← he,Functor.map_comp]
  rfl

theorem carried_fill {U : Set X} (hu : ContractibleSpace U)
    {z : Cn X (n+1)} (h : z ∈ carried U (n+1)) (hz : bdry X n z = 0) :
    ∃ t ∈ carried U (n+2), bdry X (n+1) t = z := by
  have : Mono (inc U) := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  obtain ⟨w,hw⟩ := h
  change (chains.map (inc U)).f (n+1) w = z at hw
  subst z
  have hw' : bdry (TopCat.of U) n w = 0 := by
    apply (ModuleCat.mono_iff_injective ((chains.map (inc U)).f n)).mp inferInstance
    rw [map_zero,bdry,← move]
    exact hz
  obtain ⟨t,ht⟩ := (fill_iff (chains.obj (TopCat.of U)) n).mp
    ((homology_vanish_iff U _).mp (Acyclic.of_contractible U _ (Nat.succ_pos _))) w hw'
  exact ⟨_,⟨t,rfl⟩,(move (chains.map (inc U)) _ _ t).trans (congrArg _ ht)⟩

theorem carried_aug_fill {U : Set X} (hu : ContractibleSpace U)
    {z : Cn X 0} (h : z ∈ carried U 0) (hz : aug X z = 0) :
    ∃ t ∈ carried U 1, bdry X 0 t = z := by
  obtain ⟨w,hw⟩ := h
  change (chains.map (inc U)).f 0 w = z at hw
  subst z
  rw [← ModuleCat.comp_apply,aug_natural] at hz
  obtain ⟨t,ht⟩ := aug_fill w hz
  exact ⟨_,⟨t,rfl⟩,(move (chains.map (inc U)) _ _ t).trans (congrArg _ ht)⟩

theorem carried_lift {U : Set X} (hu : ContractibleSpace U) (c : ℤ) :
    ∃ z ∈ carried U 0, aug X z = c := by
  let p : TopCat.of U := Classical.arbitrary U
  refine ⟨(chains.map (inc U)).f 0 (gen (pt p) c),⟨_,rfl⟩,?_⟩
  rw [← ModuleCat.comp_apply,aug_natural,← ModuleCat.comp_apply,gen_aug]
  rfl

end
end MO406199.MV.Bary

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

variable {F H K : Finset G} {u v : ℍ} {g : G}

def line (u v : ℍ) (t : unitInterval) := (1-t.val) • u + t.val • v

theorem rate_line (g : G) (u v : ℍ) (t : unitInterval) :
    rate g (line u v t) = (1-t.val) * rate g u + t.val * rate g v := by
  rw [line,rate_add,rate_scale,rate_scale]

theorem line_lt {a b c d : ℝ} (h : a < b) (k : c < d) (t : unitInterval) :
    (1-t.val)*a+t.val*c < (1-t.val)*b+t.val*d := by
  rcases lt_or_eq_of_le t.property.2 with e|e
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr e))
      (mul_le_mul_of_nonneg_left k.le t.property.1)
  simp [e,k]

theorem Cut.line (a : Cut F u) (b : Cut F v) (t : unitInterval) :
    Cut F (Cell.line u v t) := by
  intro i hi j hj
  rw [rate_line,rate_line]
  exact line_lt (a i hi j hj) (b i hi j hj) t

theorem High.line (a : High g u) (b : High g v) (t : unitInterval) :
    High g (Cell.line u v t) := by
  constructor
  · intro i
    rw [rate_line,rate_line]
    exact add_le_add (mul_le_mul_of_nonneg_left (a.1 i) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (b.1 i) t.property.1)
  rw [rate_line]
  simpa only [mul_zero,add_zero] using line_lt a.2 b.2 t

theorem high_in {x : S} (a : Cut F x.val) (h : F.Nonempty) (hg : g • x ∈ domain) :
    g ∈ F ∧ High g x.val := by
  have b := (top_iff _ _).mp hg
  obtain ⟨i,hi⟩ := h
  exact ⟨Classical.byContradiction fun hn => (a i hi g hn).not_ge (b i),b,region_positive hg⟩

abbrev vec (x : flagSet F H K) : ℍ := x.val.val.val

theorem line_twin (h : F.Nonempty) (x y : flagSet F H K)
    (hy : ∀ g ∈ F, High g (vec y)) (t : unitInterval) :
    ∃ i j : G, i ≠ j ∧ High i (line (vec x) (vec y) t) ∧
      High j (line (vec x) (vec y) t) := by
  obtain ⟨i,j,hn,hi,hj⟩ := (twin_iff x.val.val).mpr x.val.property
  obtain ⟨a,b⟩ := high_in x.property.1.1 h hi
  obtain ⟨c,d⟩ := high_in x.property.1.1 h hj
  exact ⟨i,j,hn,b.line (hy i a) t,d.line (hy j c) t⟩

theorem line_ne (h : F.Nonempty) (x y : flagSet F H K)
    (hy : ∀ g ∈ F, High g (vec y)) (t : unitInterval) : line (vec x) (vec y) t ≠ 0 := by
  obtain ⟨_,_,_,a,_⟩ := line_twin h x y hy t
  exact a.ne

def slideFlag (h : F.Nonempty) (x y : flagSet F H K)
    (hy : ∀ g ∈ F, High g (vec y)) (t : unitInterval) : flagSet F H K := by
  let he := line_ne h x y hy t
  have ht : Twin (unit _ he) := by
    obtain ⟨i,j,hn,a,b⟩ := line_twin h x y hy t
    exact ⟨i,j,hn,a.unit_mem he,b.unit_mem he⟩
  exact ⟨⟨_,(twin_iff _).mp ht⟩,
    ⟨(Cut.line x.property.1.1 y.property.1.1 t).normed he,
      (Cut.line x.property.1.2 y.property.1.2 t).normed he⟩,
    (Cut.line x.property.2 y.property.2 t).normed he⟩

theorem slideFlag_cont (h : F.Nonempty) (y : flagSet F H K)
    (hy : ∀ g ∈ F, High g (vec y)) :
    Continuous (fun z : unitInterval × flagSet F H K => slideFlag h z.2 y hy z.1) := by
  have ht : Continuous (fun z : unitInterval × flagSet F H K => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun z : unitInterval × flagSet F H K => line (vec z.2) (vec y) z.1) :=
    ((continuous_const.sub ht).smul (continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
      (ht.smul continuous_const)
  exact ((((hu.norm.inv₀ (fun p => norm_ne_zero_iff.mpr
    (line_ne h p.2 y hy p.1))).smul hu).subtype_mk _).subtype_mk _).subtype_mk _

theorem flag_contractible (hf : 1 < F.card) (a : F ⊆ H) (b : H ⊆ K) (hc : Clique K) :
    ContractibleSpace (flagSet F H K) := by
  obtain ⟨y,hy⟩ := flag_point hf a b hc
  have h := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hf)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨y,⟨⟨⟨_,slideFlag_cont h y hy⟩,?_,?_⟩⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change ‖line (vec x) (vec y) 0‖⁻¹ • line (vec x) (vec y) 0 = vec x
    simp [line,vec,mem_sphere_zero_iff_norm.mp x.val.val.property]
  intro x
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change ‖line (vec x) (vec y) 1‖⁻¹ • line (vec x) (vec y) 1 = vec y
  simp [line,vec,mem_sphere_zero_iff_norm.mp y.val.val.property]

end
end MO406199.Icosa.Cell

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Matrix
namespace MO406199.MV.Bary
noncomputable section

variable {I J K : Type} {X : TopCat.{0}} {n : ℕ}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def act [Fintype J] (D : Matrix I J ℤ) (z : J → M) : I → M :=
  fun i => ∑ j, D i j • z j

theorem act_int [Fintype J] (D : Matrix I J ℤ) (z : J → ℤ) :
    act D z = D *ᵥ z := by
  funext i
  simp [act,mulVec,dotProduct]

theorem act_comp [Fintype J] [Fintype K] (D : Matrix I J ℤ) (E : Matrix J K ℤ)
    (z : K → M) : act D (act E z) = act (D * E) z := by
  funext i
  simp only [act,Finset.smul_sum,Matrix.mul_apply,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

theorem act_zero [Fintype J] (z : J → M) : act (0 : Matrix I J ℤ) z = 0 := by
  funext i
  simp [act]

theorem act_one [Fintype I] [DecidableEq I] (z : I → M) :
    act (1 : Matrix I I ℤ) z = z := by
  funext i
  simp [act,Matrix.one_apply]

theorem act_sub [Fintype J] (D : Matrix I J ℤ) (x y : J → M) :
    act D (x-y) = act D x - act D y := by
  funext i
  simp only [act,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

def Supported (U : I → Set X) (z : I → Cn X n) := ∀ i, z i ∈ carried (U i) n

def diff (z : I → Cn X (n+1)) : I → Cn X n := fun i => bdry X n (z i)

def mass (z : I → Cn X 0) : I → ℤ := fun i => aug X (z i)

theorem diff_sub (x y : I → Cn X (n+1)) : diff (x-y) = diff x - diff y := by
  funext i
  simp [diff]

theorem mass_sub (x y : I → Cn X 0) : mass (x-y) = mass x - mass y := by
  funext i
  change aug X (x i - y i) = aug X (x i) - aug X (y i)
  rw [map_sub]

theorem diff_diff (x : I → Cn X (n+2)) : diff (diff x) = 0 :=
  funext fun i => dd _ _ _ _ (x i)

theorem mass_diff (x : I → Cn X 1) : mass (diff x) = 0 :=
  funext fun i => aug_bdry (x i)

theorem diff_act [Fintype J] (D : Matrix I J ℤ) (x : J → Cn X (n+1)) :
    diff (act D x) = act D (diff x) := by
  funext i
  simp only [diff,act,map_sum,map_zsmul]

theorem mass_act [Fintype J] (D : Matrix I J ℤ) (x : J → Cn X 0) :
    mass (act D x) = D *ᵥ mass x := by
  rw [← act_int]
  funext i
  change aug X (∑ j, D i j • x j) = ∑ j, D i j • aug X (x j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ => map_zsmul _ _ _)

variable {U : I → Set X}

theorem Supported.diff_mem {z : I → Cn X (n+1)} (h : Supported U z) :
    Supported U (diff z) := fun i => carried_d (h i)

theorem Supported.sub {x y : I → Cn X n} (hx : Supported U x) (hy : Supported U y) :
    Supported U (x-y) := fun i => sub_mem (hx i) (hy i)

theorem Supported.act_mem [Fintype J] {W : J → Set X} {z : J → Cn X n}
    (h : Supported W z) (D : Matrix I J ℤ) (hw : ∀ i j, D i j ≠ 0 → W j ⊆ U i) :
    Supported U (act D z) := by
  intro i
  apply AddSubgroup.sum_mem
  intro j _
  by_cases e : D i j = 0
  · rw [e,zero_smul]; exact zero_mem _
  exact (carried (U i) n).zsmul_mem (carried_mono (hw _ _ e) (h j)) _

theorem column_fill (hu : ∀ i, ContractibleSpace (U i)) (x : I → Cn X (n+1))
    (h : Supported U x) (hx : diff x = 0) :
    ∃ y, Supported U y ∧ diff y = x := by
  choose y hy he using fun i => carried_fill (hu i) (h i) (congrFun hx i)
  exact ⟨y,hy,funext he⟩

theorem column_zero (hu : ∀ i, ContractibleSpace (U i)) (x : I → Cn X 0)
    (h : Supported U x) (hx : mass x = 0) :
    ∃ y, Supported U y ∧ diff y = x := by
  choose y hy he using fun i => carried_aug_fill (hu i) (h i) (congrFun hx i)
  exact ⟨y,hy,funext he⟩

theorem column_lift (hu : ∀ i, ContractibleSpace (U i)) (c : I → ℤ) :
    ∃ x : I → Cn X 0, Supported U x ∧ mass x = c := by
  choose x hx he using fun i => carried_lift (hu i) (c i)
  exact ⟨x,hx,funext he⟩

end
end MO406199.MV.Bary

end

section

open Matrix
namespace MO406199.Flags

abbrev Node := Fin 21
abbrev Edge := Fin 80
abbrev Tri := Fin 60
abbrev Tree := Fin 20

def src : Edge → Node :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15] : List Node).get

def dst : Edge → Node :=
  ([6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 6, 10, 11, 12, 14, 16, 17, 18, 19, 20, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 6, 9, 13, 14, 15, 16, 17, 18, 19, 20, 7, 10, 12, 13, 15, 16, 17, 18, 19, 20, 16, 17, 16, 18, 17, 19, 18, 20, 19, 20, 16, 20, 17, 18, 16, 19, 18, 19, 17, 20] : List Node).get

def ab : Tri → Edge :=
  ([0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54] : List Edge).get

def bc : Tri → Edge :=
  ([60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 60, 61, 68, 69, 70, 71, 72, 73, 76, 77, 62, 63, 64, 65, 70, 71, 76, 77, 78, 79, 60, 61, 66, 67, 74, 75, 76, 77, 78, 79, 62, 63, 68, 69, 72, 73, 74, 75, 78, 79] : List Edge).get

def ac : Tri → Edge :=
  ([5, 6, 5, 7, 6, 8, 7, 9, 8, 9, 16, 18, 17, 19, 15, 19, 16, 17, 15, 18, 25, 26, 28, 29, 25, 29, 26, 27, 27, 28, 35, 37, 36, 38, 35, 39, 37, 38, 36, 39, 45, 46, 47, 49, 45, 48, 47, 48, 46, 49, 55, 57, 58, 59, 56, 57, 55, 58, 56, 59] : List Edge).get

def tr : Tree → Edge :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 24, 30, 34, 40, 50] : List Edge).get

def d₁ : Matrix Node Edge ℤ := Matrix.of fun i j =>
  (if i = dst j then 1 else 0) - (if i = src j then 1 else 0)

def d₂ : Matrix Edge Tri ℤ := Matrix.of fun i j =>
  (if i = ab j then 1 else 0) + (if i = bc j then 1 else 0) - (if i = ac j then 1 else 0)

def forest : Matrix Edge Tree ℤ := Matrix.of fun i j => if i = tr j then 1 else 0

variable {I : Type}

theorem mul_d₁ (M : Matrix I Node ℤ) (i : I) (e : Edge) :
    (M * d₁) i e = M i (dst e) - M i (src e) := by
  simp [Matrix.mul_apply,d₁,mul_ite,mul_sub,Finset.sum_sub_distrib]

theorem mul_d₂ (M : Matrix I Edge ℤ) (i : I) (t : Tri) :
    (M * d₂) i t = M i (ab t) + M i (bc t) - M i (ac t) := by
  simp [Matrix.mul_apply,d₂,mul_ite,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem mul_forest (M : Matrix I Edge ℤ) (i : I) (j : Tree) :
    (M * forest) i j = M i (tr j) := by
  simp [Matrix.mul_apply,forest,mul_ite]

theorem ends : ∀ t, src (ab t) = src (ac t) ∧ dst (ab t) = src (bc t) ∧
    dst (bc t) = dst (ac t) := by decide +kernel

theorem complex : d₁ * d₂ = 0 := by
  ext i t
  rw [mul_d₂]
  simp only [d₁,of_apply,(ends t).1,(ends t).2.1,(ends t).2.2,Matrix.zero_apply]
  abel


def col (i : Node) : ℕ := if i.val < 6 then 0 else if i.val < 16 then 1 else 2

def A (t : Tri) := src (ab t)
def B (t : Tri) := dst (ab t)
def C (t : Tri) := dst (bc t)

def Inside (t : Tri) (i : Node) := i = A t ∨ i = B t ∨ i = C t

instance (t : Tri) (i : Node) : Decidable (Inside t i) := by unfold Inside; infer_instance

def Linked (i j : Node) := ∃ e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)

theorem colors : ∀ e, col (src e) < col (dst e) := by decide +kernel

theorem colors_tri : ∀ t, col (A t) = 0 ∧ col (B t) = 1 ∧ col (C t) = 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem inner_edges : ∀ t e, Inside t (src e) → Inside t (dst e) →
    e = ab t ∨ e = bc t ∨ e = ac t := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem full_edges : ∀ e, ∃ t, Inside t (src e) ∧ Inside t (dst e) := by decide +kernel
theorem full_nodes : ∀ i, ∃ t, Inside t i := by decide +kernel

def links : Node → List Node := ([
[6, 7, 8, 9, 10, 16, 17, 18, 19, 20],
  [8, 9, 11, 12, 13, 16, 17, 18, 19, 20],
  [6, 10, 11, 12, 14, 16, 17, 18, 19, 20],
  [7, 8, 11, 14, 15, 16, 17, 18, 19, 20],
  [6, 9, 13, 14, 15, 16, 17, 18, 19, 20],
  [7, 10, 12, 13, 15, 16, 17, 18, 19, 20],
  [0, 2, 4, 16, 17],
  [0, 3, 5, 16, 18],
  [0, 1, 3, 17, 19],
  [0, 1, 4, 18, 20],
  [0, 2, 5, 19, 20],
  [1, 2, 3, 16, 20],
  [1, 2, 5, 17, 18],
  [1, 4, 5, 16, 19],
  [2, 3, 4, 18, 19],
  [3, 4, 5, 17, 20],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 13],
  [0, 1, 2, 3, 4, 5, 6, 8, 12, 15],
  [0, 1, 2, 3, 4, 5, 7, 9, 12, 14],
  [0, 1, 2, 3, 4, 5, 8, 10, 13, 14],
  [0, 1, 2, 3, 4, 5, 9, 10, 11, 15]] : List (List Node)).get

theorem link_mem : ∀ e, dst e ∈ links (src e) ∧ src e ∈ links (dst e) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem full_triple : ∀ e, ∀ i ∈ links (src e), i ∈ links (dst e) →
    ∃ t, Inside t (src e) ∧ Inside t (dst e) ∧ Inside t i := by decide +kernel

theorem Linked.mem {i j} (h : Linked i j) : j ∈ links i := by
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact (link_mem e).1
  exact (link_mem e).2

theorem Linked.ne {i j} (h : Linked i j) : col i ≠ col j := by
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact (colors e).ne
  exact (colors e).ne'

theorem extend (S : Node → Prop) (h : ∀ i, S i → ∀ j, S j → i ≠ j → Linked i j) :
    ∃ t, ∀ i, S i → Inside t i := by
  by_cases he : ∃ e, S (src e) ∧ S (dst e)
  · obtain ⟨e,a,b⟩ := he
    by_cases hi : ∃ i, S i ∧ src e ≠ i ∧ dst e ≠ i
    · obtain ⟨i,si,p,q⟩ := hi
      obtain ⟨t,ha,hb,ht⟩ := full_triple e i (h _ a _ si p).mem (h _ b _ si q).mem
      refine ⟨t,fun j sj => ?_⟩
      by_cases u : src e = j
      · exact u ▸ ha
      by_cases v : dst e = j
      · exact v ▸ hb
      by_cases w : i = j
      · exact w ▸ ht
      have bound (k : Node) : col k ≤ 2 := by unfold col; split_ifs <;> decide
      have := (h _ a _ sj u).ne
      have := (h _ b _ sj v).ne
      have := (h _ si _ sj w).ne
      have := (h _ a _ si p).ne
      have := (h _ b _ si q).ne
      have := colors e
      have := bound (src e)
      have := bound (dst e)
      have := bound i
      have := bound j
      omega
    obtain ⟨t,ha,hb⟩ := full_edges e
    refine ⟨t,fun j sj => ?_⟩
    by_cases u : src e = j
    · exact u ▸ ha
    by_cases v : dst e = j
    · exact v ▸ hb
    exact (hi ⟨j,sj,u,v⟩).elim
  by_cases hs : ∃ i, S i
  · obtain ⟨i,si⟩ := hs
    obtain ⟨t,ht⟩ := full_nodes i
    refine ⟨t,fun j sj => ?_⟩
    by_cases u : i = j
    · exact u ▸ ht
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h i si j sj u
    · exact (he ⟨e,si,sj⟩).elim
    exact (he ⟨e,sj,si⟩).elim
  exact ⟨0,fun j sj => (hs ⟨j,sj⟩).elim⟩

end MO406199.Flags

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Filter
open scoped Simplicial

namespace MO406199.MV.Bary
noncomputable section

variable {X : TopCat.{0}} {n : ℕ}

open scoped Classical in
def coeff (x : Sx X n) : Cn X n ⟶ R :=
  Limits.Sigma.desc fun y : Sx X n => if x = y then 𝟙 R else 0

open scoped Classical in
theorem coeff_gen (x y : Sx X n) : gen y ≫ coeff x = if x = y then 𝟙 R else 0 :=
  Limits.Sigma.ι_desc _ _

theorem coeff_support {U : Set X} (z : Cn X n) (hz : z ∈ carried U n)
    (x : Sx X n) (he : coeff x z ≠ 0) : ∀ t, param x t ∈ U := by
  classical
  intro t
  by_contra hn
  have e : (chains.map (inc U)).f n ≫ coeff x = 0 := by
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of U)) (R := R) (n := n)
    intro y
    have hne : x ≠ simplex (inc U) n y := by
      intro h
      rw [h] at hn
      exact hn (param y t).property
    erw [← Category.assoc,SSet.ι_chainComplexMap_f,coeff_gen,Limits.comp_zero]
    exact if_neg hne
  obtain ⟨w,hw⟩ := hz
  apply he
  change (chains.map (inc U)).f n w = z at hw
  rw [← hw,← ModuleCat.comp_apply,e]
  rfl

def expand (s : Finset (Sx X n)) (z : Cn X n) := ∑ x ∈ s, gen x (coeff x z)

def expandable (X : TopCat.{0}) (n : ℕ) : AddSubgroup (Cn X n) where
  carrier := {z | ∀ᶠ s : Finset (Sx X n) in atTop, expand s z = z}
  zero_mem' := Eventually.of_forall fun s => by simp [expand]
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with s h k
    unfold expand at h k ⊢
    simp only [map_add,Finset.sum_add_distrib,h,k]
  neg_mem' := by
    intro a ha
    filter_upwards [ha] with s h
    unfold expand at h ⊢
    simp only [map_neg,Finset.sum_neg_distrib,h]

theorem expand_all (z : Cn X n) :
    ∀ᶠ s : Finset (Sx X n) in atTop, expand s z = z := by
  classical
  let B : Submodule ℤ (Cn X n) :=
    { carrier := (expandable X n : Set (Cn X n))
      zero_mem' := (expandable X n).zero_mem
      add_mem' := (expandable X n).add_mem
      smul_mem' := by
        intro c w hw
        have he := @Int.cast_smul_eq_zsmul ℤ _ _ _ (Cn X n).isModule c w
        rw [Int.cast_id] at he
        rw [he]
        exact (expandable X n).zsmul_mem hw c }
  apply eventually_all (Y := X) n B _ z
  intro x c
  change ∀ᶠ s : Finset (Sx X n) in atTop, expand s (gen x c) = gen x c
  filter_upwards [eventually_ge_atTop ({x} : Finset (Sx X n))] with s hs
  have h : x ∈ s := hs (Finset.mem_singleton_self _)
  rw [expand,Finset.sum_eq_single_of_mem x h]
  · rw [← ModuleCat.comp_apply (gen x) (coeff x),coeff_gen,if_pos rfl]
    rfl
  intro y _ hy
  rw [← ModuleCat.comp_apply (gen x) (coeff y),coeff_gen,if_neg hy]
  exact map_zero _

theorem expand_family {I : Type} [Fintype I] (z : I → Cn X n) :
    ∃ s : Finset (Sx X n), ∀ i, expand s (z i) = z i := by
  classical
  exact (Filter.eventually_all.mpr (fun i => expand_all (z i))).exists

end
end MO406199.MV.Bary

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section

variable {F H K : Finset G}

set_option synthInstance.maxHeartbeats 100000 in
theorem shift_clique (a : Clique K) (k : G) : Clique (shift K k) := by
  intro g hg h hh hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hg
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hh
  change i*k * (j*k)⁻¹ ∈ _
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact a _ hi _ hj (fun e => hn (by rw [e]))

theorem shift_sub (a : F ⊆ H) (k : G) : shift F k ⊆ shift H k :=
  Finset.map_subset_map.mpr a

set_option synthInstance.maxHeartbeats 100000 in
theorem unique_shift {k : G} (hf : 1 < F.card) (a : F ⊆ K) (b : shift F k ⊆ K) (hc : Clique K) :
    k = 1 := by
  obtain ⟨g,hg,h,hh,hn⟩ := Finset.one_lt_card.mp hf
  obtain ⟨i,hi⟩ := hc h (a hh) g (a hg) hn.symm
  have he : g*g⁻¹ ∈ shift K g⁻¹ := (shifted _ _).mpr (a hg)
  rw [mul_inv_cancel] at he
  obtain ⟨x,hx,_⟩ := realizes (shift_clique hc _) he
  let y := g⁻¹ • x
  have ht (u : G) (hu : u ∈ K) : u • y ∈ domain := by
    unfold y
    rw [← mul_smul]
    exact (across hx.1 _).mpr (hx.2 _ ((shifted _ _).mpr hu))
  have hf' (s : G) (hs : g*s ∈ K) (hs' : h*s ∈ K) : (g*s) • y ∈ face i := by
    refine ⟨in_cap (ht _ hs),(across (ht _ hs) _).mp ?_⟩
    rw [hi,← mul_smul,mul_assoc,inv_mul_cancel_left]
    exact ht _ hs'
  have e := face_inj i (hf' k (b ((shifted _ _).mpr hg)) (b ((shifted _ _).mpr hh)))
    (hf' 1 (by rw [mul_one]; exact a hg) (by rw [mul_one]; exact a hh))
    ((orbit_proj _ _).trans (orbit_proj _ _).symm)
  apply mul_left_cancel (a := g)
  exact Subtype.ext (mul_right_cancel (show (g*k).val*y = (g*1).val*y from e))

theorem view_mem (x : liftSk) : projSk x ∈ view F ↔ ∃ k, x ∈ star (shift F k) := by
  constructor
  · rintro ⟨y,hy,he⟩
    have h : projection y.val = projection x.val := congrArg Subtype.val he
    obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.mp
      (show y.val ∈ MulAction.orbit G x.val from Quotient.exact h)
    exact ⟨k,(cut_shift _ _).mp (by rw [hk]; exact hy)⟩
  rintro ⟨k,hk⟩
  have e := orbit_proj x.val k
  exact ⟨⟨_,show projection (k • x.val) ∈ skeleton from e.symm ▸ x.property⟩,(cut_shift _ _).mpr hk,Subtype.ext e⟩

theorem fixed_lift (hf : 1 < F.card) (a : F ⊆ K) (hc : Clique K) {x : liftSk}
    (hx : x ∈ star K) (h : projSk x ∈ view F) : x ∈ star F := by
  obtain ⟨k,hk⟩ := (view_mem _).mp h
  have sub := nested hk hx ((shift_card F k).le.trans (Finset.card_le_card a))
  have he := unique_shift hf a sub hc
  have hk' := (cut_shift _ k).mpr hk
  rwa [he,one_smul] at hk'

theorem view_shift (F : Finset G) (k : G) : view (shift F k) = view F := by
  ext x
  obtain ⟨y,hy,he⟩ := x.property
  let z : liftSk := ⟨y,show projection y ∈ skeleton from he.symm ▸ x.property⟩
  have hz : projSk z = x := Subtype.ext he
  rw [← hz,view_mem,view_mem]
  constructor
  · rintro ⟨j,hj⟩
    rw [shift_twice] at hj
    exact ⟨_,hj⟩
  rintro ⟨j,hj⟩
  exact ⟨k⁻¹*j,by rwa [shift_twice,mul_inv_cancel_left]⟩

theorem flag_image (hf : 1 < F.card) (a : F ⊆ H) (b : H ⊆ K) (hc : Clique K) :
    projSk '' flagSet F H K = view F ∩ view H ∩ view K := by
  ext x
  constructor
  · rintro ⟨z,⟨⟨u,v⟩,w⟩,rfl⟩
    exact ⟨⟨⟨z,u,rfl⟩,⟨z,v,rfl⟩⟩,z,w,rfl⟩
  rintro ⟨⟨u,v⟩,z,w,rfl⟩
  exact ⟨z,⟨⟨fixed_lift hf (a.trans b) hc w u,
    fixed_lift (hf.trans_le (Finset.card_le_card a)) b hc w v⟩,w⟩,rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem star_inj (hk : 1 < K.card) (hc : Clique K) : Set.InjOn projSk (star K) := by
  intro x hx y hy he
  have h : projection x.val = projection y.val := congrArg Subtype.val he
  obtain ⟨k,he'⟩ := MulAction.mem_orbit_iff.mp
    (show x.val ∈ MulAction.orbit G y.val from Quotient.exact h)
  have hs : Cut (shift K k) y.val.val := (cut_shift _ _).mp (by rw [he'];exact hx)
  have e := unique_shift hk (Finset.Subset.refl K) (nested hs hy (shift_card _ _).le) hc
  rw [e,one_smul] at he'
  exact Subtype.ext he'.symm

theorem view_contract (hf : 1 < F.card) (a : F ⊆ H) (b : H ⊆ K) (hc : Clique K) :
    ContractibleSpace (view F ∩ view H ∩ view K : Set skeleton) := by
  rw [← flag_image hf a b hc]
  have ho : IsOpen (flagSet F H K) := ((star_open F).inter (star_open H)).inter (star_open K)
  have hi : Set.InjOn projSk (flagSet F H K) :=
    (star_inj (hf.trans_le (Finset.card_le_card (a.trans b))) hc).mono Set.inter_subset_right
  let f : flagSet F H K → skeleton := fun x => projSk x.val
  have he : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (((covering.continuous.comp continuous_subtype_val).subtype_mk _).comp continuous_subtype_val)
    (fun x y h => Subtype.ext (hi x.property y.property h))
    (proj_open.comp ho.isOpenMap_subtype_val)
  have hr : Set.range f = projSk '' flagSet F H K := Set.range_domRestrict _ _
  rw [← hr]
  exact he.isEmbedding.toHomeomorph.contractibleSpace_iff.mp (flag_contractible hf a b hc)

end
end MO406199.Icosa.Cell

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Matrix
namespace MO406199.MV.Bary
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {X : TopCat.{0}} {n : ℕ}

def onS (U : Set X) (x : Sx X n) := ∀ t, param x t ∈ U

omit [Fintype I] in
theorem act_coeff (D : Matrix I J ℤ) (z : J → Cn X n) (x : Sx X n) :
    (fun i => (coeff x (act D z i) : ℤ)) = D *ᵥ (fun j => (coeff x (z j) : ℤ)) := by
  rw [← act_int]
  funext i
  change coeff x (∑ j, D i j • z j) = ∑ j, D i j • coeff x (z j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ => map_zsmul _ _ _)

omit [Fintype I] in
theorem act_sum {M Y : Type} [AddCommGroup M] (D : Matrix I J ℤ) (i : I)
    (s : Finset Y) (f : Y → J → M) :
    act D (fun j => ∑ x ∈ s, f x j) i = ∑ x ∈ s, act D (f x) i := by
  simp only [act,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem row_lift (W : J → Set X) (hw : ∀ j, IsOpen (W j))
    (D : Matrix I J ℤ) (z : I → Cn X n)
    (h : ∀ x : Sx X n, ∃ w : J → ℤ, (∀ j, w j ≠ 0 → onS (W j) x) ∧
      D *ᵥ w = (fun i => coeff x (z i))) :
    ∃ y, Supported W y ∧ act D y = z := by
  choose w hs he using h
  obtain ⟨s,ht⟩ := expand_family z
  refine ⟨fun j => ∑ x ∈ s, gen x (w x j),?_,?_⟩
  · intro j
    apply AddSubgroup.sum_mem
    intro x _
    by_cases hn : w x j = 0
    · rw [hn]; exact (show gen x 0 ∈ carried (W j) n by rw [map_zero];exact zero_mem _)
    exact carried_gen (hw j) x _ (hs _ _ hn)
  funext i
  apply Eq.trans _ (ht i)
  rw [act_sum D i s (fun x j => gen x (w x j)),expand]
  apply Finset.sum_congr rfl
  intro x _
  have e := congrFun (he x) i
  rw [← act_int] at e
  change (∑ j, D i j • w x j) = coeff x (z i) at e
  have e' : (∑ j, D i j • (w x j : R)) = coeff x (z i) := e
  rw [← e',map_sum,act]
  exact Finset.sum_congr rfl (fun _ _ => (map_zsmul _ _ _).symm)

theorem total_act {M : Type} [AddCommGroup M] (D : Matrix I J ℤ) (hd : ∀ j, ∑ i, D i j = 0)
    (z : J → M) : ∑ i, act D z i = 0 := by
  unfold act
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_smul,hd,zero_smul]

theorem total_diff (z : I → Cn X (n+1)) :
    ∑ i, diff z i = bdry X n (∑ i, z i) := (map_sum _ _ _).symm

structure ChartRows (V : I → Set X) (W : J → Set X) {K : Type} [Fintype K] (U : K → Set X)
    (D : Matrix I J ℤ) (E : Matrix J K ℤ) : Prop where
  vo : ∀ i, IsOpen (V i)
  cover : ∀ x, ∃ i, x ∈ V i
  conV : ∀ i, ContractibleSpace (V i)
  conW : ∀ j, ContractibleSpace (W j)
  conU : ∀ k, ContractibleSpace (U k)
  supportD : ∀ i j, D i j ≠ 0 → W j ⊆ V i
  supportE : ∀ j k, E j k ≠ 0 → U k ⊆ W j
  total : ∀ j, ∑ i, D i j = 0
  comp : D * E = 0
  first : ∀ m (z : I → Cn X m), Supported V z → ∑ i, z i = 0 →
    ∃ w, Supported W w ∧ act D w = z
  second : ∀ m (w : J → Cn X m), Supported W w → act D w = 0 →
    ∃ u, Supported U u ∧ act E u = w

end
end MO406199.MV.Bary

end

section

open scoped Quaternion
namespace MO406199.Icosa.Cell
open Golden MO406199.Flags

abbrev Slot := Fin 13
abbrev Seed := Fin 63

def delta : Slot → Slot → Slot :=
  ([
    ([12, 12, 12, 12, 9, 10, 5, 12, 12, 6, 4, 12, 0] : List Slot).get,
    ([12, 12, 9, 5, 12, 2, 12, 12, 3, 8, 12, 12, 1] : List Slot).get,
    ([12, 7, 12, 8, 12, 12, 12, 3, 11, 12, 12, 1, 2] : List Slot).get,
    ([12, 11, 10, 12, 12, 12, 12, 12, 12, 2, 1, 9, 3] : List Slot).get,
    ([7, 12, 12, 12, 12, 6, 8, 5, 0, 12, 12, 12, 4] : List Slot).get,
    ([8, 0, 12, 12, 1, 12, 12, 12, 9, 4, 12, 12, 5] : List Slot).get,
    ([11, 12, 12, 12, 10, 12, 12, 0, 12, 12, 7, 4, 6] : List Slot).get,
    ([12, 12, 4, 12, 11, 12, 2, 12, 6, 12, 12, 8, 7] : List Slot).get,
    ([12, 4, 5, 12, 2, 7, 12, 1, 12, 12, 12, 12, 8] : List Slot).get,
    ([1, 10, 12, 0, 12, 3, 12, 12, 12, 12, 5, 12, 9] : List Slot).get,
    ([3, 12, 12, 6, 12, 12, 9, 12, 12, 11, 12, 0, 10] : List Slot).get,
    ([12, 12, 6, 7, 12, 12, 3, 10, 12, 12, 2, 12, 11] : List Slot).get,
    ([2, 6, 0, 4, 3, 11, 1, 9, 10, 7, 8, 5, 12] : List Slot).get] : List (Slot → Slot)).get

def anchors : Seed → List Slot :=
  ([[12],
    [0, 12],
    [2, 12],
    [1, 12],
    [6, 12],
    [3, 12],
    [4, 12],
    [5, 12],
    [11, 12],
    [7, 12],
    [9, 12],
    [8, 12],
    [10, 12],
    [0, 4, 12],
    [2, 7, 12],
    [3, 9, 12],
    [0, 5, 12],
    [2, 8, 12],
    [10, 11, 12],
    [0, 6, 12],
    [1, 5, 12],
    [2, 11, 12],
    [0, 9, 12],
    [1, 2, 12],
    [6, 7, 12],
    [0, 10, 12],
    [2, 3, 12],
    [4, 8, 12],
    [1, 3, 12],
    [4, 5, 12],
    [6, 11, 12],
    [1, 8, 12],
    [3, 10, 12],
    [4, 6, 12],
    [1, 9, 12],
    [6, 10, 12],
    [7, 8, 12],
    [3, 11, 12],
    [4, 7, 12],
    [5, 9, 12],
    [5, 8, 12],
    [7, 11, 12],
    [9, 10, 12],
    [0, 4, 5, 12],
    [1, 3, 9, 12],
    [2, 7, 8, 12],
    [6, 10, 11, 12],
    [0, 4, 6, 12],
    [1, 5, 8, 12],
    [2, 7, 11, 12],
    [3, 9, 10, 12],
    [0, 5, 9, 12],
    [1, 2, 8, 12],
    [3, 10, 11, 12],
    [4, 6, 7, 12],
    [0, 6, 10, 12],
    [1, 5, 9, 12],
    [2, 3, 11, 12],
    [4, 7, 8, 12],
    [0, 9, 10, 12],
    [1, 2, 3, 12],
    [4, 5, 8, 12],
    [6, 7, 11, 12]] : List (List Slot)).get

def extendBy : Seed → Slot → Seed :=
  ([
    ([1, 3, 2, 5, 6, 7, 4, 9, 11, 10, 12, 8, 0] : List Seed).get,
    ([1, 0, 0, 0, 13, 16, 19, 0, 0, 22, 25, 0, 1] : List Seed).get,
    ([0, 23, 2, 26, 0, 0, 0, 14, 17, 0, 0, 21, 2] : List Seed).get,
    ([0, 3, 23, 28, 0, 20, 0, 0, 31, 34, 0, 0, 3] : List Seed).get,
    ([19, 0, 0, 0, 33, 0, 4, 24, 0, 0, 35, 30, 4] : List Seed).get,
    ([0, 28, 26, 5, 0, 0, 0, 0, 0, 15, 32, 37, 5] : List Seed).get,
    ([13, 0, 0, 0, 6, 29, 33, 38, 27, 0, 0, 0, 6] : List Seed).get,
    ([16, 20, 0, 0, 29, 7, 0, 0, 40, 39, 0, 0, 7] : List Seed).get,
    ([0, 0, 21, 37, 0, 0, 30, 41, 0, 0, 18, 8, 8] : List Seed).get,
    ([0, 0, 14, 0, 38, 0, 24, 9, 36, 0, 0, 41, 9] : List Seed).get,
    ([22, 34, 0, 15, 0, 39, 0, 0, 0, 10, 42, 0, 10] : List Seed).get,
    ([0, 31, 17, 0, 27, 40, 0, 36, 11, 0, 0, 0, 11] : List Seed).get,
    ([25, 0, 0, 32, 0, 0, 35, 0, 0, 42, 12, 18, 12] : List Seed).get,
    ([13, 0, 0, 0, 13, 43, 47, 0, 0, 0, 0, 0, 13] : List Seed).get,
    ([0, 0, 14, 0, 0, 0, 0, 14, 45, 0, 0, 49, 14] : List Seed).get,
    ([0, 44, 0, 15, 0, 0, 0, 0, 0, 15, 50, 0, 15] : List Seed).get,
    ([16, 0, 0, 0, 43, 16, 0, 0, 0, 51, 0, 0, 16] : List Seed).get,
    ([0, 52, 17, 0, 0, 0, 0, 45, 17, 0, 0, 0, 17] : List Seed).get,
    ([0, 0, 0, 53, 0, 0, 46, 0, 0, 0, 18, 18, 18] : List Seed).get,
    ([19, 0, 0, 0, 47, 0, 19, 0, 0, 0, 55, 0, 19] : List Seed).get,
    ([0, 20, 0, 0, 0, 20, 0, 0, 48, 56, 0, 0, 20] : List Seed).get,
    ([0, 0, 21, 57, 0, 0, 0, 49, 0, 0, 0, 21, 21] : List Seed).get,
    ([22, 0, 0, 0, 0, 51, 0, 0, 0, 22, 59, 0, 22] : List Seed).get,
    ([0, 23, 23, 60, 0, 0, 0, 0, 52, 0, 0, 0, 23] : List Seed).get,
    ([0, 0, 0, 0, 54, 0, 24, 24, 0, 0, 0, 62, 24] : List Seed).get,
    ([25, 0, 0, 0, 0, 0, 55, 0, 0, 59, 25, 0, 25] : List Seed).get,
    ([0, 60, 26, 26, 0, 0, 0, 0, 0, 0, 0, 57, 26] : List Seed).get,
    ([0, 0, 0, 0, 27, 61, 0, 58, 27, 0, 0, 0, 27] : List Seed).get,
    ([0, 28, 60, 28, 0, 0, 0, 0, 0, 44, 0, 0, 28] : List Seed).get,
    ([43, 0, 0, 0, 29, 29, 0, 0, 61, 0, 0, 0, 29] : List Seed).get,
    ([0, 0, 0, 0, 0, 0, 30, 62, 0, 0, 46, 30, 30] : List Seed).get,
    ([0, 31, 52, 0, 0, 48, 0, 0, 31, 0, 0, 0, 31] : List Seed).get,
    ([0, 0, 0, 32, 0, 0, 0, 0, 0, 50, 32, 53, 32] : List Seed).get,
    ([47, 0, 0, 0, 33, 0, 33, 54, 0, 0, 0, 0, 33] : List Seed).get,
    ([0, 34, 0, 44, 0, 56, 0, 0, 0, 34, 0, 0, 34] : List Seed).get,
    ([55, 0, 0, 0, 0, 0, 35, 0, 0, 0, 35, 46, 35] : List Seed).get,
    ([0, 0, 45, 0, 58, 0, 0, 36, 36, 0, 0, 0, 36] : List Seed).get,
    ([0, 0, 57, 37, 0, 0, 0, 0, 0, 0, 53, 37, 37] : List Seed).get,
    ([0, 0, 0, 0, 38, 0, 54, 38, 58, 0, 0, 0, 38] : List Seed).get,
    ([51, 56, 0, 0, 0, 39, 0, 0, 0, 39, 0, 0, 39] : List Seed).get,
    ([0, 48, 0, 0, 61, 40, 0, 0, 40, 0, 0, 0, 40] : List Seed).get,
    ([0, 0, 49, 0, 0, 0, 62, 41, 0, 0, 0, 41, 41] : List Seed).get,
    ([59, 0, 0, 50, 0, 0, 0, 0, 0, 42, 42, 0, 42] : List Seed).get,
    ([43, 0, 0, 0, 43, 43, 0, 0, 0, 0, 0, 0, 43] : List Seed).get,
    ([0, 44, 0, 44, 0, 0, 0, 0, 0, 44, 0, 0, 44] : List Seed).get,
    ([0, 0, 45, 0, 0, 0, 0, 45, 45, 0, 0, 0, 45] : List Seed).get,
    ([0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 46, 46, 46] : List Seed).get,
    ([47, 0, 0, 0, 47, 0, 47, 0, 0, 0, 0, 0, 47] : List Seed).get,
    ([0, 48, 0, 0, 0, 48, 0, 0, 48, 0, 0, 0, 48] : List Seed).get,
    ([0, 0, 49, 0, 0, 0, 0, 49, 0, 0, 0, 49, 49] : List Seed).get,
    ([0, 0, 0, 50, 0, 0, 0, 0, 0, 50, 50, 0, 50] : List Seed).get,
    ([51, 0, 0, 0, 0, 51, 0, 0, 0, 51, 0, 0, 51] : List Seed).get,
    ([0, 52, 52, 0, 0, 0, 0, 0, 52, 0, 0, 0, 52] : List Seed).get,
    ([0, 0, 0, 53, 0, 0, 0, 0, 0, 0, 53, 53, 53] : List Seed).get,
    ([0, 0, 0, 0, 54, 0, 54, 54, 0, 0, 0, 0, 54] : List Seed).get,
    ([55, 0, 0, 0, 0, 0, 55, 0, 0, 0, 55, 0, 55] : List Seed).get,
    ([0, 56, 0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 56] : List Seed).get,
    ([0, 0, 57, 57, 0, 0, 0, 0, 0, 0, 0, 57, 57] : List Seed).get,
    ([0, 0, 0, 0, 58, 0, 0, 58, 58, 0, 0, 0, 58] : List Seed).get,
    ([59, 0, 0, 0, 0, 0, 0, 0, 0, 59, 59, 0, 59] : List Seed).get,
    ([0, 60, 60, 60, 0, 0, 0, 0, 0, 0, 0, 0, 60] : List Seed).get,
    ([0, 0, 0, 0, 61, 61, 0, 0, 61, 0, 0, 0, 61] : List Seed).get,
    ([0, 0, 0, 0, 0, 0, 62, 62, 0, 0, 0, 62, 62] : List Seed).get] : List (Slot → Seed)).get

def repSeed : Node → Seed := ([1, 3, 5, 7, 9, 11, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 47, 51, 55, 59] : List Seed).get
def orb : Seed → Node := ([0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20] : List Node).get
def pivot : Seed → Slot := ([12, 12, 0, 12, 1, 12, 3, 12, 5, 12, 7, 12, 8, 12, 0, 4, 12, 0, 5, 12, 6, 0, 12, 0, 9, 12, 0, 10, 12, 3, 1, 12, 8, 1, 12, 1, 9, 12, 3, 11, 12, 5, 8, 12, 4, 0, 5, 12, 6, 0, 4, 12, 0, 5, 9, 12, 6, 0, 10, 12, 0, 10, 9] : List Slot).get
def joinAt : Edge → Slot := ([12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 6, 0, 12, 12, 12, 4, 6, 0, 6, 0, 4, 0, 12, 8, 12, 4, 4, 5, 0, 0, 12, 6, 3, 11, 12, 12, 6, 12, 6, 10, 0, 9, 9, 3, 5, 0, 0, 9, 10, 9, 0, 10, 12, 9, 12, 0, 6, 0, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 4, 0, 6, 0, 4, 6, 5, 0, 6, 10] : List Slot).get

def rowsOf (i : Node) := anchors (repSeed i)

def coordA (i : Slot) := if h : i.val < 12 then label (mate ⟨i.val,h⟩) else first
def coordB (i : Slot) := if h : i.val < 12 then label ⟨i.val,h⟩ else first

def adj (i j : Slot) := i = j ∨ delta i j ≠ 12
instance (i j : Slot) : Decidable (adj i j) := by unfold adj; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem delta_check : ∀ i j, (adj i j →
    prod (coordA i) (coordB j) = twice (coordA (delta i j))) ∧
    ((prod (coordA i) (coordB j)).r = (0,2) → adj i j) ∧
    (i = j → delta i j = 12) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem rep_check : ∀ i, 12 ∈ rowsOf i ∧ 1 < (rowsOf i).toFinset.card ∧
    ∀ j ∈ rowsOf i, ∀ k ∈ rowsOf i, adj j k := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem extend_check : ∀ i k, (∀ j ∈ anchors i, adj k j) →
    (anchors (extendBy i k)).toFinset = insert k (anchors i).toFinset := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem orbit_check : ∀ i : Seed, i ≠ 0 →
    pivot i ∈ rowsOf (orb i) ∧ (anchors i).toFinset =
      ((rowsOf (orb i)).map (fun x => delta x (pivot i))).toFinset := by decide +kernel

def fits (i j : Node) (k : Slot) :=
  k ∈ rowsOf j ∧ ∀ x ∈ rowsOf i, x ∈ (rowsOf j).map (fun y => delta y k)
instance (i j : Node) (k : Slot) : Decidable (fits i j k) := by unfold fits; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem join_check : ∀ e, fits (src e) (dst e) (joinAt e) ∧
    (rowsOf (src e)).toFinset.card < (rowsOf (dst e)).toFinset.card := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fits_check : ∀ i j, (∃ k ∈ rowsOf j, fits i j k) →
    i = j ∨ ∃ e, src e = i ∧ dst e = j := by decide +kernel

end MO406199.Icosa.Cell

end

section

open Matrix
namespace MO406199.Flags
def digitsB := (([508703276694149225336278354227959522531341530355487880936350324902929554, 504805849784997240348497850080273455429204059023248114948821026999968914, 500930359097098979019017565154805933735471052612448132121294020658406546, 757159403546438960026871557549677683309655253187755901804883095658767506, 532428135073539732482386015453052773471191764558923187143083075547243666, 477260381585760643040188590158878835622042835047018346553675808642770066, 252899692258048077580995810434768932943086247826262954938438526337361042, 756727201904644292780471203824011051603705342821867280350891238876587154, 535871305665806925440974588644356635262371180665619679309384641409524882, 473755588724668912694204285754514944859925126703072048759779371124335762, 477637715526758866410356949705704117568566931351219849314345254876947602, 531927556132150771506455497086859956388703210280627747472403782385083538, 531988230821692876336847146514709643051822527395006442588394240902505618, 477638663337383883425037139624100937421025413676775819195380739854640274, 477638678146924899315891519018823580437179879293236021990400809685820562, 531988230821692876336847146514709643051822527395006442444279044236715154, 531989178632317893351527336433106462904281009720562412469148242313553042, 477638663337383883425037139624100937421025413676775819193128931451020434, 531988216012151860445992767119987000035668061778546239793338978109301906, 477699338026925988255428789051950624084144730791154514293356791272645778, 725662588544665076313207549560090071427516297636840767070899067087824018, 280082073294341991318244686406190362793062370163478839782851432730403986, 725662588544665076313207549560090071427516297791621133923782890304906386, 283964305614411683448676736578720509045331643280161137083364118717080722, 283964305614411683448676736578720509045331643434903715781012947917677714, 725662588544665076313207549560090071427516297636878619789738319087740050, 729544820864734768443639599732620217679785570908001190546019882143130770, 280082073294341991318244686406190362793062370163781661533565448729732242, 729544820864734768443639599732620217679785570905582748610980265088066706, 283964305614411683448676736578720509045331643260818314746158015067006098, 256789535036293645562420070373169616688696482390305437905098513668711570, 504374490638322817851818850730222815435570443771719305847548410835051666, 504374490638322817851818850730222815458936423363946458573678591861138578, 505252403520753941910065435408587765013911527611356117493138579499066514, 752837359122783114199464215765640963784110893862269520537828563995927698, 256789535036293645562420070373169616688737126437675255510284001715233938, 505252403520753941910065435408587765034681348870795542121961313167549586, 504374490638322817851818850730222815438167226026286833776514407351264402, 505252403520753941910065435408587765013586999154177376483313224285496466, 752837359122783114199464215765640963617957315160992522160515087916934290, 280074475999800839525836066286055135108761110765653928287152188443665554, 729552418159275920236048219648862919353781699623419906893902975989261458, 729552418159275920236048219827622785237448427037034545897275389219775634, 280074475999800839525836066311187805869223480314074699116956065190192274, 729552418159275920236048219852711889221120950182805021546871517392479378, 280074475999800839525836066286098776322318721123593106080555312716784786, 280074475999800839525836066308400202085583186142055751102418537759188114, 729552418159275920236048219830411058951998596806653437430571297944446098, 280074475999800839525836066489599211975339200461775859291861865529418898, 729552418159275920236048219649216813015379475625421816485632014929175698, 756720447105222613141103409097127255219314114224707574248573743674238098, 252906447053854146401852944263410851437724115606500197817661509761311890, 252906447053854146596788135412440557496843034790787827343019611901207698, 756720447105222613165096162144351564623683954747282190036716451327976594, 252906447053854146404846190960516873795637649874205190209605588105110674, 756720447105222613357038186522146039858642678927879116341858112557884562, 252906447053854146620734108989288736360151308932427766478572238651597970, 756720447105222613141150907900340509564155733981770853446712561481884818, 756720447105222613356663950759136995530150147880401703121137465331098770, 252906447053854146405226181386222908554370607930711423794716130566284434] : List ℕ).get)
def digitsP := (([2635253551433856210, 2635284337761298066, 2635249780469081242, 2635249153521296530, 2635249154460820626, 2635530628363789458, 2637500953200764050, 2653263551896560786, 2779364341462934674, 3788170657993925778, 2635248526321853578, 2635249161977013394, 2635249222106555538, 2635249703142892690, 2635244755340567634, 2635253551433589906, 2635213969014989458, 2635284337759167634, 2635249153387074706, 2635249153387046034] : List ℕ).get)

def entry (m j : ℕ) : ℤ := ((m / 8^j % 8 : ℕ) : ℤ) - 2

def invRows (i : Tri) (j : Edge) := entry (digitsB i) j.val
def paths (i : Tree) (j : Node) := entry (digitsP i) j.val

def back : Matrix Tri Edge ℤ := Matrix.of invRows

def pathM : Matrix Tree Node ℤ := Matrix.of paths

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate : ∀ i j : Tri, invRows i (ab j) + invRows i (bc j) - invRows i (ac j)
    = if i = j then 1 else 0 := by decide +kernel

theorem left_inv : back * d₂ = 1 := by
  ext i j
  rw [mul_d₂,Matrix.one_apply]
  exact certificate i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tree_zero : back * forest = 0 := by
  have h : ∀ i j, invRows i (tr j) = 0 := by decide +kernel
  ext i j
  rw [mul_forest]
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tree_one : pathM * d₁ * forest = 1 := by
  have h : ∀ i j, paths i (dst (tr j)) - paths i (src (tr j)) =
      if i = j then 1 else 0 := by decide +kernel
  ext i j
  rw [mul_forest,mul_d₁,Matrix.one_apply]
  exact h i j

theorem contraction : d₂ * back + forest * (pathM * d₁) = 1 := by
  let e : Edge ≃ Tri ⊕ Tree := (finSumFinEquiv (m := 60) (n := 20)).symm
  rw [← Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows_eq_one_comm e,
    Matrix.fromRows_mul_fromCols,left_inv,tree_zero,tree_one,Matrix.mul_assoc,
    complex,Matrix.mul_zero,Matrix.fromBlocks_one]

theorem injective (c : Tri → ℤ) (hc : d₂ *ᵥ c = 0) : c = 0 := by
  have h := congrArg (back.mulVec) hc
  rw [mulVec_mulVec,left_inv,one_mulVec,mulVec_zero] at h
  exact h

theorem exact_one (c : Edge → ℤ) (hc : d₁ *ᵥ c = 0) : d₂ *ᵥ (back *ᵥ c) = c := by
  have h := congrArg (fun A : Matrix Edge Edge ℤ => A *ᵥ c) contraction
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,hc,mulVec_zero,
    mulVec_zero,add_zero,one_mulVec] at h
  exact h

end MO406199.Flags

end

section

open Matrix

namespace MO406199.Flags

variable {I : Type} [DecidableEq I]

theorem three (x : I → ℤ) (a b c : I) (p : a ≠ b) (q : a ≠ c) (r : b ≠ c)
    (h : ∀ i, x i ≠ 0 → i = a ∨ i = b ∨ i = c) :
    x = Pi.single a (x a) + Pi.single b (x b) + Pi.single c (x c) := by
  ext i
  by_cases u : i = a
  · subst i; simp [p,q]
  by_cases v : i = b
  · subst i; simp [p.symm,r]
  by_cases w : i = c
  · subst i; simp [q.symm,r.symm]
  have hz : x i = 0 := Classical.byContradiction fun hn => ((h i hn).resolve_left u).elim v w
  simp [u,v,w,hz]

theorem single_edge (e : Edge) (x : ℤ) :
    d₁ *ᵥ Pi.single e x = Pi.single (dst e) x - Pi.single (src e) x := by
  ext i
  rw [mulVec,dotProduct_single]
  simp [d₁,Pi.single_apply,sub_mul]

theorem single_tri (t : Tri) (x : ℤ) :
    d₂ *ᵥ Pi.single t x = Pi.single (ab t) x + Pi.single (bc t) x - Pi.single (ac t) x := by
  ext i
  rw [mulVec,dotProduct_single]
  simp [d₂,Pi.single_apply,sub_mul,add_mul]

theorem separate : ∀ t, A t ≠ B t ∧ A t ≠ C t ∧ B t ≠ C t ∧
    ab t ≠ bc t ∧ ab t ≠ ac t ∧ bc t ≠ ac t := by decide +kernel

def inE (S : Node → Prop) (e : Edge) := S (src e) ∧ S (dst e)
def inT (S : Node → Prop) (t : Tri) := S (A t) ∧ S (B t) ∧ S (C t)

variable (S : Node → Prop) (t : Tri)

theorem row_node (hs : ∀ i, S i → Inside t i)
    (z : Node → ℤ) (hz : ∀ i, z i ≠ 0 → S i) (he : ∑ i, z i = 0) :
    ∃ w : Edge → ℤ, (∀ i, w i ≠ 0 → inE S i) ∧ d₁ *ᵥ w = z := by
  obtain ⟨p,q,r,_⟩ := separate t
  have ez := three z (A t) (B t) (C t) p q r (fun i h => hs _ (hz i h))
  have eq := congrArg (fun u : Node → ℤ => ∑ i, u i) ez
  simp only [Pi.add_apply,Finset.sum_add_distrib,Finset.sum_pi_single',Finset.mem_univ,
    if_true,he] at eq
  by_cases ha : S (A t)
  · refine ⟨Pi.single (ab t) (z (B t)) + Pi.single (ac t) (z (C t)),?_,?_⟩
    · intro i hi
      by_cases b : i = ab t
      · subst i
        have hn : z (B t) ≠ 0 := by simpa [Pi.single_apply,(separate t).2.2.2.2.1] using hi
        exact ⟨ha,hz _ hn⟩
      by_cases c : i = ac t
      · subst i
        have hn : z (C t) ≠ 0 := by simpa [Pi.single_apply,b] using hi
        rw [inE,← (ends t).1,← (ends t).2.2]
        exact ⟨ha,hz _ hn⟩
      simp [b,c] at hi
    rw [mulVec_add,single_edge,single_edge,← (ends t).1,← (ends t).2.2]
    apply Eq.trans _ ez.symm
    change Pi.single (B t) _ - Pi.single (A t) _ + (Pi.single (C t) _ - Pi.single (A t) _) = _
    rw [show z (A t) = -(z (B t) + z (C t)) by omega,Pi.single_neg,Pi.single_add]
    abel
  have za : z (A t) = 0 := Classical.byContradiction fun h => ha (hz _ h)
  have zb : z (B t) = -z (C t) := by omega
  refine ⟨Pi.single (bc t) (z (C t)),?_,?_⟩
  · intro i hi
    by_cases e : i = bc t
    · subst i
      have hn : z (C t) ≠ 0 := by simpa using hi
      rw [inE,← (ends t).2.1]
      exact ⟨hz (B t) (by rw [zb];exact neg_ne_zero.mpr hn),hz _ hn⟩
    simp [e] at hi
  rw [single_edge,← (ends t).2.1]
  apply Eq.trans _ ez.symm
  rw [za,zb,Pi.single_zero,zero_add,Pi.single_neg]
  change Pi.single (C t) _ - Pi.single (B t) _ = _
  abel

theorem row_edge (hs : ∀ i, S i → Inside t i)
    (z : Edge → ℤ) (hz : ∀ i, z i ≠ 0 → inE S i) (he : d₁ *ᵥ z = 0) :
    ∃ w : Tri → ℤ, (∀ i, w i ≠ 0 → inT S i) ∧ d₂ *ᵥ w = z := by
  obtain ⟨p,q,r,u,v,w⟩ := separate t
  have ez := three z (ab t) (bc t) (ac t) u v w (fun i h =>
    inner_edges _ _ (hs _ (hz _ h).1) (hs _ (hz _ h).2))
  have h := congrArg d₁.mulVec ez
  rw [he,mulVec_add,mulVec_add,single_edge,single_edge,single_edge,
    ← (ends t).1,← (ends t).2.1,← (ends t).2.2] at h
  change (0 : Node → ℤ) = Pi.single (B t) _ - Pi.single (A t) _ +
    (Pi.single (C t) _ - Pi.single (B t) _) + (Pi.single (C t) _ - Pi.single (A t) _) at h
  have a := congrFun h (A t)
  have b := congrFun h (B t)
  simp [p,q,r,p.symm] at a b
  have e : z (bc t) = z (ab t) := by omega
  have f : z (ac t) = -z (ab t) := by omega
  refine ⟨Pi.single t (z (ab t)),?_,?_⟩
  · intro i hi
    by_cases k : i = t
    · subst i
      have hn : z (ab t) ≠ 0 := by simpa using hi
      exact ⟨(hz _ hn).1,(hz _ hn).2,(hz _ (e.symm ▸ hn : z (bc t) ≠ 0)).2⟩
    simp [k] at hi
  rw [single_tri]
  apply Eq.trans _ ez.symm
  rw [e,f,Pi.single_neg,sub_eq_add_neg]

end MO406199.Flags

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Matrix
namespace MO406199.Flags
noncomputable section
open MV MV.Bary

variable {X : TopCat.{0}} (V : Node → Set X)

def pairU (e : Edge) := V (src e) ∩ V (dst e)
def triU (t : Tri) := V (A t) ∩ V (B t) ∩ V (C t)

theorem edge_on {n : ℕ} (x : Sx X n) (e : Edge) :
    onS (pairU V e) x ↔ inE (fun i => onS (V i) x) e :=
  ⟨fun h => ⟨fun t => (h t).1,fun t => (h t).2⟩,fun h t => ⟨h.1 t,h.2 t⟩⟩

theorem tri_on {n : ℕ} (x : Sx X n) (t : Tri) :
    onS (triU V t) x ↔ inT (fun i => onS (V i) x) t :=
  ⟨fun h => ⟨fun u => (h u).1.1,fun u => (h u).1.2,fun u => (h u).2⟩,
    fun h u => ⟨⟨h.1 u,h.2.1 u⟩,h.2.2 u⟩⟩

theorem d₁_support (i : Node) (e : Edge) (h : d₁ i e ≠ 0) : pairU V e ⊆ V i := by
  by_cases a : i = src e
  · subst i; exact Set.inter_subset_left
  by_cases b : i = dst e
  · subst i; exact Set.inter_subset_right
  simp [d₁,a,b] at h

theorem d₂_support (e : Edge) (t : Tri) (h : d₂ e t ≠ 0) : triU V t ⊆ pairU V e := by
  by_cases a : e = ab t
  · subst e; exact Set.inter_subset_left
  by_cases b : e = bc t
  · subst e
    rw [pairU,← (ends t).2.1]
    exact fun _ hx => ⟨hx.1.2,hx.2⟩
  by_cases c : e = ac t
  · subst e
    rw [pairU,← (ends t).1,← (ends t).2.2]
    exact fun _ hx => ⟨hx.1.1,hx.2⟩
  simp [d₂,a,b,c] at h

theorem total_d₁ (e : Edge) : ∑ i, d₁ i e = 0 := by
  simp [d₁,Finset.sum_sub_distrib]

variable (hl : ∀ x : X, ∀ i, x ∈ V i → ∀ j, x ∈ V j → i ≠ j → Linked i j)
    (ho : ∀ i, IsOpen (V i))

include hl in
theorem simplex_flag {n : ℕ} (x : Sx X n) :
    ∃ t, ∀ i, onS (V i) x → Inside t i := by
  apply extend
  intro i hi j hj hn
  exact hl _ _ (hi stdSimplex.barycenter) _ (hj stdSimplex.barycenter) hn

include hl ho in
theorem exact_first (m : ℕ) (z : Node → Cn X m) (hz : Supported V z)
    (he : ∑ i, z i = 0) : ∃ w, Supported (pairU V) w ∧ act d₁ w = z := by
  apply row_lift _ (fun e => (ho (src e)).inter (ho (dst e)))
  intro x
  obtain ⟨t,ht⟩ := simplex_flag V hl x
  let c : Node → ℤ := fun i => coeff x (z i)
  have hs (i : Node) (hi : c i ≠ 0) : onS (V i) x := coeff_support _ (hz i) x hi
  have hc : ∑ i, c i = 0 := by
    change (∑ i, coeff x (z i)) = (0 : R)
    rw [← map_sum,he,map_zero]
  obtain ⟨w,hw,he'⟩ := row_node _ t ht c hs hc
  exact ⟨w,fun i hi => (edge_on V x i).mpr (hw i hi),he'⟩

include hl ho in
theorem exact_second (m : ℕ) (z : Edge → Cn X m) (hz : Supported (pairU V) z)
    (he : act d₁ z = 0) : ∃ w, Supported (triU V) w ∧ act d₂ w = z := by
  apply row_lift _ (fun t => ((ho (A t)).inter (ho (B t))).inter (ho (C t)))
  intro x
  obtain ⟨t,ht⟩ := simplex_flag V hl x
  let c : Edge → ℤ := fun i => coeff x (z i)
  have hs (i : Edge) (hi : c i ≠ 0) : inE (fun j => onS (V j) x) i :=
    (edge_on V x i).mp (coeff_support _ (hz i) x hi)
  have hc : d₁ *ᵥ c = 0 := by
    unfold c
    rw [← act_coeff,he]
    funext i
    exact map_zero _
  obtain ⟨w,hw,he'⟩ := row_edge _ t ht c hs hc
  exact ⟨w,fun i hi => (tri_on V x i).mpr (hw i hi),he'⟩

end
end MO406199.Flags

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology Matrix
namespace MO406199.MV.Bary
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    {X : TopCat.{0}} {n : ℕ}
    {V : I → Set X} {W : J → Set X} {U : K → Set X}
    {D : Matrix I J ℤ} {E : Matrix J K ℤ}

theorem top_inj (L : Matrix K J ℤ) (hL : L * E = 1) (x : K → Cn X n)
    (hx : act E x = 0) : x = 0 := by
  have h := congrArg (act L) hx
  rw [act_comp,hL,act_one] at h
  have ez {M : Type} [AddCommGroup M] : act L (0 : J → M) = 0 := by
    funext i; simp [act]
  exact h.trans ez

namespace ChartRows

variable (r : ChartRows V W U D E)
  (L : Matrix K J ℤ) (hL : L * E = 1)
  (hD : ∀ c : J → ℤ, D *ᵥ c = 0 → E *ᵥ (L *ᵥ c) = c)

include r L hL in
theorem fill_top (x : K → Cn X n) (hx : Supported U x) (y : J → Cn X (n+1))
    (he : act E x = diff y) : ∃ u, Supported U u ∧ diff u = x := by
  cases n with
  | zero =>
    apply column_zero r.conU x hx
    have ht := congrArg mass he
    rw [mass_act,mass_diff] at ht
    have h := congrArg L.mulVec ht
    rw [mulVec_mulVec,hL,one_mulVec,mulVec_zero] at h
    exact h
  | succ n =>
    apply column_fill r.conU x hx
    apply top_inj L hL
    rw [← diff_act,he,diff_diff]

include r L hL hD in
theorem fill_middle (y : J → Cn X n) (hy : Supported W y) (z : I → Cn X (n+1))
    (he : act D y = diff z) : ∃ v, Supported W v ∧ act D (diff v) = act D y := by
  suffices ∃ u : K → Cn X n, Supported U u ∧
      ∃ v, Supported W v ∧ diff v = y - act E u by
    obtain ⟨u,_,v,hv,h⟩ := this
    exact ⟨v,hv,by rw [h,act_sub,act_comp,r.comp,act_zero,sub_zero]⟩
  cases n with
  | zero =>
    have ht := congrArg mass he
    rw [mass_act,mass_diff] at ht
    obtain ⟨u,hu,h⟩ := column_lift r.conU (L *ᵥ mass y)
    refine ⟨u,hu,column_zero r.conW _ (hy.sub (hu.act_mem E r.supportE)) ?_⟩
    rw [mass_sub,mass_act,h,hD _ ht,sub_self]
  | succ n =>
    have ht : act D (diff y) = 0 := by rw [← diff_act,he,diff_diff]
    obtain ⟨x,hx,h⟩ := r.second _ _ hy.diff_mem ht
    obtain ⟨u,hu,hu'⟩ := r.fill_top L hL x hx y h
    refine ⟨u,hu,column_fill r.conW _ (hy.sub (hu.act_mem E r.supportE)) ?_⟩
    rw [diff_sub,diff_act,hu',h,sub_self]

include r L hL hD in
theorem fill_small (z : I → Cn X (n+1)) (hz : Supported V z)
    (he : bdry X n (∑ i, z i) = 0) :
    ∃ p, bdry X (n+1) p = ∑ i, z i := by
  obtain ⟨y,hy,h⟩ := r.first n _ hz.diff_mem ((total_diff _).trans he)
  obtain ⟨v,hv,he'⟩ := r.fill_middle L hL hD y hy z h
  have ht : diff (z - act D v) = 0 := by rw [diff_sub,diff_act,he',h,sub_self]
  obtain ⟨w,_,hw⟩ := column_fill r.conV _ (hz.sub (hv.act_mem D r.supportD)) ht
  refine ⟨∑ i, w i,?_⟩
  rw [← total_diff,hw]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,total_act D r.total,sub_zero]

include r L hL hD in
theorem acyclic : Acyclic X := by
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    apply (homology_vanish_iff X (n+1)).mpr
    rw [fill_iff]
    intro z hz
    obtain ⟨t,w,hw,he⟩ := finiteCover V r.vo r.cover z hz
    have hc : bdry X n (∑ i, w i) = 0 := by
      rw [he,bdry,map_sub,hz,dd,sub_zero]
    obtain ⟨p,hp⟩ := r.fill_small L hL hD w hw hc
    refine ⟨p+t,?_⟩
    rw [map_add,← show bdry X (n+1) p = (chains.obj X).d (n+2) (n+1) p from rfl,
      hp,he,sub_add_cancel]

end ChartRows
end
end MO406199.MV.Bary

end

section

open scoped Quaternion
open Quaternion

namespace MO406199.Icosa.Cell
noncomputable section
open Golden MO406199.Flags

def tag (i : Slot) : G := if h : i.val < 12 then neighbor (mate ⟨i.val,h⟩) else 1

theorem tag_last : tag 12 = 1 := rfl

theorem tag_coord (i : Slot) : (tag i).val.val = quat (coordA i) := by
  unfold tag coordA
  split
  · exact neighbor_coord _
  exact quat_first.symm

set_option synthInstance.maxHeartbeats 100000 in
theorem tag_inv (i : Slot) : ((tag i)⁻¹ : G).val.val = quat (coordB i) := by
  unfold tag coordB
  split
  · rw [mate_inverse,inv_inv]
    exact neighbor_coord _
  rw [inv_one]
  exact quat_first.symm

theorem tag_inj : Function.Injective tag := by
  intro i j he
  have h : Function.Injective coordA := by
    have a : ∀ i j, coordA i = coordA j → i = j := by decide +kernel
    exact fun _ _ => a _ _
  apply h
  apply quat_inj
  rw [← tag_coord,← tag_coord,he]

theorem tag_near (i : Slot) (hi : i ≠ 12) : tag i ∈ Set.range neighbor := by
  have h := (show ∀ k : Slot, k ≠ 12 → k.val < 12 by decide +kernel) i hi
  exact ⟨mate ⟨i.val,h⟩,by rw [tag,dif_pos h]⟩

theorem tag_exists {g : G} (hg : g = 1 ∨ g ∈ Set.range neighbor) : ∃ i, tag i = g := by
  rcases hg with rfl|⟨i,rfl⟩
  · exact ⟨12,rfl⟩
  have e : ∀ j, mate (mate j) = j := by decide +kernel
  refine ⟨(mate i).castSucc,?_⟩
  unfold tag
  rw [dif_pos (show (mate i).castSucc.val < 12 from (mate i).isLt)]
  exact congrArg neighbor (e i)

theorem tag_delta {i j : Slot} (ha : adj i j) :
    tag (delta i j) = tag i * (tag j)⁻¹ := by
  apply Subtype.ext
  apply Subtype.ext
  change (tag (delta i j)).val.val = (tag i).val.val * ((tag j)⁻¹ : G).val.val
  rw [tag_coord,tag_coord,tag_inv,quat_mul ((delta_check _ _).1 ha)]

theorem tag_adj {i j : Slot} (ha : tag i * (tag j)⁻¹ ∈ Set.range neighbor) : adj i j := by
  apply (delta_check i j).2.1
  apply value_inj
  have h := (range_neighbor _).mp ha
  change ((tag i).val.val * ((tag j)⁻¹ : G).val.val).re = _ at h
  rw [tag_coord,tag_inv,re_mul] at h
  simp only [prod,value_sub,value_times,quat] at h ⊢
  rw [show value (0,2) = 2 * Real.goldenRatio by norm_num [value]]
  linarith

def tagged (A : Finset Slot) : Finset G := A.map ⟨tag,tag_inj⟩

theorem mem_tag {g : G} {A : Finset Slot} :
    g ∈ tagged A ↔ ∃ i ∈ A, tag i = g := Finset.mem_map

abbrev tile (i : Node) := tagged (rowsOf i).toFinset

theorem tile_size (i : Node) : 1 < (tile i).card := by
  rw [tile,tagged,Finset.card_map]
  exact (rep_check i).2.1

theorem tile_clique (i : Node) : Clique (tile i) := by
  intro g hg h hh hn
  obtain ⟨j,hj,rfl⟩ := mem_tag.mp hg
  obtain ⟨k,hk,rfl⟩ := mem_tag.mp hh
  have ha := (rep_check i).2.2 _ (List.mem_toFinset.mp hj) _ (List.mem_toFinset.mp hk)
  rw [← tag_delta ha]
  exact tag_near _ (Or.resolve_left ha (fun e => hn (congrArg _ e)))

theorem delta_image {i : Node} {k : Slot} (hk : k ∈ rowsOf i) :
    tagged ((rowsOf i).map (fun x => delta x k)).toFinset = shift (tile i) (tag k)⁻¹ := by
  ext g
  constructor
  · intro hg
    obtain ⟨j,hj,rfl⟩ := mem_tag.mp hg
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    rw [tag_delta ((rep_check i).2.2 _ hl _ hk),shifted]
    exact mem_tag.mpr ⟨l,List.mem_toFinset.mpr hl,rfl⟩
  intro hg
  obtain ⟨h,hh,rfl⟩ := Finset.mem_map.mp hg
  obtain ⟨l,hl,rfl⟩ := mem_tag.mp hh
  have h := List.mem_toFinset.mp hl
  exact mem_tag.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,h,rfl⟩),
    tag_delta ((rep_check i).2.2 _ h _ hk)⟩

theorem all_seeds (A : Finset Slot) (ha : ∀ i ∈ A, ∀ j ∈ A, adj i j) :
    ∃ s : Seed, (anchors s).toFinset = insert 12 A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by decide +kernel⟩
  | @insert k A _ ih =>
    obtain ⟨s,hs⟩ := ih (fun i hi j hj =>
      ha i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    refine ⟨extendBy s k,?_⟩
    have h : ∀ j ∈ anchors s, adj k j := by
      intro j hj
      have h' := List.mem_toFinset.mpr hj
      rw [hs] at h'
      rcases Finset.mem_insert.mp h' with rfl|h
      · exact (show ∀ i, adj i 12 by decide +kernel) k
      exact ha k (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem h)
    rw [extend_check s k h,hs,Finset.insert_comm]

end
end MO406199.Icosa.Cell

end

section

open scoped Quaternion
open Topology Quaternion

namespace MO406199.Icosa.Cell
noncomputable section
open Golden MO406199.Flags

def V (i : Node) := view (tile i)

theorem V_open (i : Node) : IsOpen (V i) := view_open _

theorem V_contract (i : Node) : ContractibleSpace (V i) := by
  have h := view_contract (tile_size i) (Finset.Subset.refl _) (Finset.Subset.refl _) (tile_clique i)
  rw [Set.inter_self,Set.inter_self] at h
  exact h

set_option synthInstance.maxHeartbeats 100000 in
theorem seed_match (F : Finset G) (ho : 1 ∈ F) (hc : Clique F) :
    ∃ s, tagged (anchors s).toFinset = F := by
  classical
  let A := Finset.univ.filter (fun i => tag i ∈ F)
  have h (i) : i ∈ A ↔ tag i ∈ F := by simp [A]
  have ha : ∀ i ∈ A, ∀ j ∈ A, adj i j := by
    intro i hi j hj
    by_cases e : i = j
    · exact Or.inl e
    exact tag_adj (hc _ ((h _).mp hi) _ ((h _).mp hj) (fun he => e (tag_inj he)))
  obtain ⟨s,hs⟩ := all_seeds A ha
  have ht : 12 ∈ A := (h _).mpr ho
  refine ⟨s,?_⟩
  rw [hs,Finset.insert_eq_of_mem ht]
  ext g
  constructor
  · intro hg
    obtain ⟨i,hi,rfl⟩ := mem_tag.mp hg
    exact (h _).mp hi
  intro hg
  have hn : g = 1 ∨ g ∈ Set.range neighbor := by
    by_cases e : g = 1
    · exact Or.inl e
    right
    simpa only [inv_one,mul_one] using hc g hg 1 ho e
  obtain ⟨i,rfl⟩ := tag_exists hn
  exact mem_tag.mpr ⟨i,(h _).mpr hg,rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem V_cover (x : skeleton) : ∃ i, x ∈ V i := by
  obtain ⟨y,_,he⟩ := x.property
  let z : liftSk := ⟨y,show projection y ∈ skeleton from he.symm ▸ x.property⟩
  obtain ⟨F,hf,hc,hz⟩ := maxima z
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hf)
  have ho : 1 ∈ shift F g⁻¹ := by
    simpa only [mul_inv_cancel] using (shifted g g⁻¹).mpr hg
  obtain ⟨s,hs⟩ := seed_match _ ho (shift_clique hc _)
  have hn : s ≠ 0 := by
    intro e
    have h := congrArg Finset.card hs
    rw [tagged,Finset.card_map,shift_card,e,show (anchors 0).toFinset.card = 1 by decide] at h
    exact hf.ne h
  obtain ⟨hp,hr⟩ := orbit_check s hn
  rw [hr,delta_image hp] at hs
  have h := congrArg view hs
  rw [view_shift,view_shift] at h
  exact ⟨orb s,show x ∈ view (tile (orb s)) from h.symm ▸ (show x ∈ view F from
    ⟨z,hz,Subtype.ext he⟩)⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem fits_iff (i j : Node) (k : Slot) (hk : k ∈ rowsOf j) :
    fits i j k ↔ shift (tile i) (tag k) ⊆ tile j := by
  have h : fits i j k ↔ tile i ⊆ shift (tile j) (tag k)⁻¹ := by
    rw [← delta_image hk,tile,tagged,tagged,Finset.map_subset_map]
    simp [fits,hk,Finset.subset_iff]
  rw [h]
  constructor
  · intro a
    have b := shift_sub a (tag k)
    rw [shift_twice,inv_mul_cancel] at b
    intro g hg
    have e := b hg
    exact (shifted (F := tile j) g 1).mp (by rw [mul_one]; exact e)
  intro a
  have b := shift_sub a (tag k)⁻¹
  rw [shift_twice,mul_inv_cancel] at b
  intro g hg
  apply b
  simpa only [mul_one] using (shifted g 1).mpr hg

theorem edge_sub (e : Edge) : shift (tile (src e)) (tag (joinAt e)) ⊆ tile (dst e) :=
  (fits_iff _ _ _ (join_check e).1.1).mp (join_check e).1

theorem edge_lt (e : Edge) : (tile (src e)).card < (tile (dst e)).card := by
  simp only [tile,tagged,Finset.card_map]
  exact (join_check e).2

set_option synthInstance.maxHeartbeats 100000 in
theorem V_pair {i j : Node} {x : skeleton} (hi : x ∈ V i) (hj : x ∈ V j)
    (h : (tile i).card ≤ (tile j).card) : i = j ∨ ∃ e, src e = i ∧ dst e = j := by
  obtain ⟨z,hz,rfl⟩ := hj
  obtain ⟨k,hk⟩ := (view_mem _).mp hi
  have hs := nested hk hz ((shift_card _ _).le.trans h)
  have h1 : 1 ∈ tile i := mem_tag.mpr ⟨12,List.mem_toFinset.mpr (rep_check i).1,rfl⟩
  have ht := hs ((shifted 1 k).mpr h1)
  rw [one_mul] at ht
  obtain ⟨l,hl,rfl⟩ := mem_tag.mp ht
  have hm := List.mem_toFinset.mp hl
  exact fits_check _ _ ⟨l,hm,(fits_iff _ _ _ hm).mpr hs⟩

theorem V_edge (e : Edge) : ContractibleSpace (V (src e) ∩ V (dst e) : Set skeleton) := by
  have hf : 1 < (shift (tile (src e)) (tag (joinAt e))).card := by
    rw [shift_card]; exact tile_size _
  have h := view_contract hf (edge_sub e) (Finset.Subset.refl _) (tile_clique _)
  rw [view_shift,Set.inter_assoc,Set.inter_self] at h
  exact h

theorem V_chain (e f : Edge) (he : dst e = src f) :
    ContractibleSpace (V (src e) ∩ V (dst e) ∩ V (dst f) : Set skeleton) := by
  have hs := edge_sub e
  rw [he] at hs
  have h := shift_sub hs (tag (joinAt f))
  have hf : 1 < (shift (shift (tile (src e)) (tag (joinAt e))) (tag (joinAt f))).card := by
    rw [shift_card,shift_card]; exact tile_size _
  have ht := view_contract hf h (edge_sub f) (tile_clique _)
  rw [view_shift,view_shift,view_shift,← he] at ht
  exact ht

end
end MO406199.Icosa.Cell

end

section

open OMA.S_mo_406199 CategoryTheory AlgebraicTopology Topology

namespace MO406199.Icosa.Cell
open MO406199.Flags MO406199.MV.Bary

theorem V_linked (x : skeleton) (i : Node) (hi : x ∈ V i) (j : Node) (hj : x ∈ V j)
    (hn : i ≠ j) : Linked i j := by
  rcases le_total (tile i).card (tile j).card with h|h
  · obtain ⟨e,a,b⟩ := (V_pair hi hj h).resolve_left hn
    exact ⟨e,Or.inl ⟨a,b⟩⟩
  obtain ⟨e,a,b⟩ := (V_pair hj hi h).resolve_left hn.symm
  exact ⟨e,Or.inr ⟨a,b⟩⟩

theorem V_triangle (t : Tri) :
    ContractibleSpace (triU (X := TopCat.of skeleton) V t) :=
  V_chain (ab t) (bc t) (ends t).2.1

theorem V_nerve (s : Finset Node) :
    (∃ x : skeleton, ∀ i ∈ s, x ∈ V i) ↔
      ∃ t : Tri, s ⊆ ({Flags.A t,Flags.B t,Flags.C t} : Finset Node) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := Flags.extend (fun i => x ∈ V i) (V_linked x)
    refine ⟨t,fun i hi => ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact ht i (hx i hi)
  rintro ⟨t,ht⟩
  have := V_triangle t
  obtain ⟨x,hx⟩ := Classical.arbitrary (triU (X := TopCat.of skeleton) V t)
  refine ⟨x,fun i hi => ?_⟩
  have h := ht hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact hx.1.1
  · exact hx.1.2
  exact hx.2

theorem no_four (s : Finset Node) (x : skeleton) (h : ∀ i ∈ s, x ∈ V i) : s.card ≤ 3 := by
  obtain ⟨_,ht⟩ := (V_nerve s).mp ⟨x,h⟩
  exact (Finset.card_le_card ht).trans Finset.card_le_three

theorem V_rows : ChartRows (X := TopCat.of skeleton) V
    (pairU (X := TopCat.of skeleton) V) (triU (X := TopCat.of skeleton) V) d₁ d₂ where
  vo := V_open
  cover := V_cover
  conV := V_contract
  conW := V_edge
  conU := V_triangle
  supportD := d₁_support (X := TopCat.of skeleton) V
  supportE := d₂_support (X := TopCat.of skeleton) V
  total := total_d₁
  comp := Flags.complex
  first := exact_first (X := TopCat.of skeleton) V V_linked V_open
  second := exact_second (X := TopCat.of skeleton) V V_linked V_open

theorem skeleton_acyclic : Acyclic skeleton :=
  V_rows.acyclic back left_inv exact_one

end MO406199.Icosa.Cell

theorem OMA.solution : type_of% @OMA.S_mo_406199.main :=
  MO406199.Icosa.Cell.reduce_to_skeleton MO406199.Icosa.Cell.skeleton_acyclic

end
