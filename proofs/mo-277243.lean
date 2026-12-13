import OMAStatements.S_mo_277243
/- References:
Taras Banakh, Does each weakly feathered topological group admit an injective homomorphism into a feathered topological group?, 2017, https://mathoverflow.net/questions/277243
-/
import Mathlib.GroupTheory.SemidirectProduct

noncomputable section

open Set Filter Topology
open OMA.S_mo_277243

namespace Mo277243

def DiscreteRat := Multiplicative ℚ

instance : CommGroup DiscreteRat := inferInstanceAs (CommGroup (Multiplicative ℚ))
instance : TopologicalSpace DiscreteRat := ⊥
instance : DiscreteTopology DiscreteRat := ⟨rfl⟩
instance : Countable DiscreteRat := inferInstanceAs (Countable ℚ)
instance : IsTopologicalGroup DiscreteRat where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

abbrev Bit := Multiplicative (ZMod 2)
abbrev Lamps := DiscreteRat → Bit

/-- Translation of the lamp coordinates by a discrete rational. -/
def shift : DiscreteRat →* MulAut Lamps where
  toFun d :=
    { toFun := fun a x => a (x * d)
      invFun := fun a x => a (x * d⁻¹)
      left_inv := by intro a; ext x; simp [mul_assoc]
      right_inv := by intro a; ext x; simp [mul_assoc]
      map_mul' := by intros; rfl }
  map_one' := by ext a x; change a (x * 1) = a x; rw [mul_one]
  map_mul' d e := by ext a x; change a (x * (d * e)) = a (x * d * e); rw [mul_assoc]

lemma continuous_shift {X : Type*} [TopologicalSpace X]
    {d : X → DiscreteRat} {a : X → Lamps} (hd : Continuous d) (ha : Continuous a) :
    Continuous (fun x => shift (d x) (a x)) := by
  apply continuous_pi
  intro q
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : ∀ᶠ y in 𝓝 x, d y = d x :=
    hd.continuousAt.eventually (isOpen_discrete {d x} |>.mem_nhds (mem_singleton _))
  apply ((continuous_apply (q * d x)).comp ha).continuousAt.congr
  filter_upwards [he] with y hy
  change a y (q * d x) = a y (q * d y)
  rw [hy]

abbrev Wreath := SemidirectProduct Lamps DiscreteRat shift

abbrev wreathEquiv : Wreath ≃ Lamps × DiscreteRat := SemidirectProduct.equivProd

instance : TopologicalSpace Wreath := TopologicalSpace.induced wreathEquiv inferInstance

lemma wreathInducing : IsInducing wreathEquiv := ⟨rfl⟩

lemma continuous_left : Continuous (fun x : Wreath => (wreathEquiv x).1) :=
  continuous_fst.comp wreathInducing.continuous

lemma continuous_right : Continuous (fun x : Wreath => (wreathEquiv x).2) :=
  continuous_snd.comp wreathInducing.continuous

instance : IsTopologicalGroup Wreath where
  continuous_mul := by
    apply wreathInducing.continuous_iff.mpr
    apply Continuous.prodMk
    · exact (continuous_left.comp continuous_fst).mul
        (continuous_shift (continuous_right.comp continuous_fst)
          (continuous_left.comp continuous_snd))
    · exact (continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd)
  continuous_inv := by
    apply wreathInducing.continuous_iff.mpr
    apply Continuous.prodMk
    · exact continuous_shift continuous_right.inv continuous_left.inv
    · exact continuous_right.inv

instance : SecondCountableTopology Wreath :=
  (IsEmbedding.mk wreathInducing wreathEquiv.injective).secondCountableTopology

instance : T2Space Wreath :=
  T2Space.of_injective_continuous wreathEquiv.injective wreathInducing.continuous

abbrev Index := Module.Free.ChooseBasisIndex ℚ ℝ
def basis : Module.Basis Index ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

lemma index_uncountable : ¬ Countable Index := by
  intro h
  let := h
  have hc : Countable ℝ := Countable.of_equiv (Index →₀ ℚ) basis.repr.toEquiv.symm
  exact not_countable (α := ℝ) hc

def coef (i : Index) : Multiplicative ℝ →* DiscreteRat where
  toFun x := Multiplicative.ofAdd (basis.coord i x.toAdd)
  map_one' := map_zero (basis.coord i)
  map_mul' x y := map_add (basis.coord i) x.toAdd y.toAdd

abbrev Ambient := Multiplicative ℝ × (Index → Wreath)

/-- A real coordinate determines the shift in every Hamel basis coordinate. -/
def countergroup : Subgroup Ambient where
  carrier := {x | ∀ i, (wreathEquiv (x.2 i)).2 = coef i x.1}
  one_mem' := by
    intro i
    exact (map_one (coef i)).symm
  mul_mem' := by
    intro x y hx hy i
    change (wreathEquiv (x.2 i)).2 * (wreathEquiv (y.2 i)).2 = coef i (x.1 * y.1)
    rw [map_mul, hx i, hy i]
  inv_mem' := by
    intro x hx i
    change (wreathEquiv (x.2 i)).2⁻¹ = coef i x.1⁻¹
    rw [map_inv, hx i]

abbrev Countergroup := countergroup
abbrev Base := Index → Lamps

def base : Base →* Countergroup where
  toFun a := ⟨(1, fun i => SemidirectProduct.inl (a i)), by
    intro i
    exact (map_one (coef i)).symm⟩
  map_one' := Subtype.ext (Prod.ext rfl (funext fun i => map_one SemidirectProduct.inl))
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · funext i
      exact map_mul SemidirectProduct.inl (a i) (b i)

lemma continuous_base : Continuous base := by
  exact (continuous_const.prodMk (continuous_pi fun i => wreathInducing.continuous_iff.mpr
    ((continuous_apply i).prodMk continuous_const))).subtype_mk _

lemma injective_base : Function.Injective base := by
  intro a b h
  funext i
  exact congrArg (fun x : Countergroup => (wreathEquiv (x.val.2 i)).1) h

def liftReal : Multiplicative ℝ →* Countergroup where
  toFun r := ⟨(r, fun i => SemidirectProduct.inr (coef i r)), fun _ => rfl⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext i
    change SemidirectProduct.inr (coef i 1) = (1 : Wreath)
    rw [map_one, map_one]
  map_mul' r s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext i
    change SemidirectProduct.inr (coef i (r * s)) =
      SemidirectProduct.inr (coef i r) * SemidirectProduct.inr (coef i s)
    rw [map_mul, map_mul]

lemma conjugate_liftReal (r : Multiplicative ℝ) (a : Base) :
    liftReal r * base a * (liftReal r)⁻¹ = base (fun i => shift (coef i r) (a i)) := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv]
    change r * 1 * r⁻¹ = 1
    simp
  · funext i
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply,
      Pi.inv_apply]
    change SemidirectProduct.inr (coef i r) * SemidirectProduct.inl (a i) *
      (SemidirectProduct.inr (coef i r))⁻¹ = SemidirectProduct.inl _
    rw [← map_inv, ← SemidirectProduct.inl_aut]

lemma base_preimage :
    range base = (fun x : Countergroup => x.val.1) ⁻¹' {1} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact mem_singleton 1
  · intro hx
    have h : x.val.1 = 1 := hx
    refine ⟨fun i => (wreathEquiv (x.val.2 i)).1, Subtype.ext (Prod.ext h.symm ?_)⟩
    funext i
    apply wreathEquiv.injective
    apply Prod.ext
    · rfl
    · change 1 = (wreathEquiv (x.val.2 i)).2
      rw [x.property i, h, map_one]

lemma weakly_feathered : IsWeaklyFeathered Countergroup := by
  refine ⟨range base, range_nonempty _, ?_, ?_⟩
  · simpa only [image_univ] using isCompact_univ.image continuous_base
  · rw [base_preimage]
    exact IsGδ.preimage (continuous_fst.comp continuous_subtype_val) isClosed_singleton.isGδ



section Product

variable {R D I : Type} [Group R] [Group D] [TopologicalSpace R] [TopologicalSpace D]

/-- An open identity neighborhood in the subgroup sees only finitely many factors. -/
lemma subgroup_cylinder (S : Subgroup (R × (I → D))) {V : Set S}
    (hv : IsOpen V) (h1 : 1 ∈ V) :
    ∃ (A : Set R) (J : Finset I) (B : I → Set D),
      IsOpen A ∧ (1 : R) ∈ A ∧
      (∀ i ∈ J, IsOpen (B i) ∧ (1 : D) ∈ B i) ∧
      ∀ x : S, x.val.1 ∈ A → (∀ i ∈ J, x.val.2 i ∈ B i) → x ∈ V := by
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp hv
  have hm : ((1 : R), (1 : I → D)) ∈ U := by
    change (1 : S) ∈ Subtype.val ⁻¹' U
    rw [he]
    exact h1
  obtain ⟨A, C, ha, hc, hA, hC, hsub⟩ := isOpen_prod_iff.mp hu 1 1 hm
  obtain ⟨J, B, hB, hBC⟩ := isOpen_pi_iff.mp hc 1 hC
  refine ⟨A, J, B, ha, hA, hB, ?_⟩
  intro x hx hxi
  rw [← he]
  exact hsub ⟨hx, hBC hxi⟩

variable [IsTopologicalGroup R] [IsTopologicalGroup D]
  [SecondCountableTopology R] [SecondCountableTopology D]

lemma small_left_cover {G E : Type*} [Group G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [SecondCountableTopology E]
    (p : G →* E) (V : Set E) (hv : IsOpen V) (h1 : 1 ∈ V) :
    ∃ C : Set G, C.Countable ∧ ∀ g : G, ∃ c ∈ C, p (c⁻¹ * g) ∈ V := by
  let : SecondCountableTopology p.range := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense
    (α := p.range)
  obtain ⟨rep, hrep⟩ := p.rangeRestrict_surjective.hasRightInverse
  refine ⟨rep '' D, hD.image _, ?_⟩
  intro g
  let U : Set p.range := (fun z : p.range => (z.val)⁻¹ * p g) ⁻¹' V
  have ho : IsOpen U := hv.preimage (continuous_subtype_val.inv.mul continuous_const)
  have hn : U.Nonempty := by
    refine ⟨p.rangeRestrict g, ?_⟩
    change (p g)⁻¹ * p g ∈ V
    simpa using h1
  obtain ⟨z, hzD, hzU⟩ := hd.exists_mem_open ho hn
  refine ⟨rep z, mem_image_of_mem _ hzD, ?_⟩
  have hr : p (rep z) = z.val := congrArg Subtype.val (hrep z)
  change z.val⁻¹ * p g ∈ V at hzU
  simpa only [map_mul, map_inv, hr] using hzU

lemma subgroup_omega_narrow (S : Subgroup (R × (I → D))) : IsOmegaNarrow S := by
  classical
  have left (U : Set S) (hu : IsOpen U) (hU : U.Nonempty) :
      ∃ C : Set S, C.Countable ∧ ∀ g : S, ∃ c ∈ C, ∃ u ∈ U, g = c * u := by
    obtain ⟨u, hmem⟩ := hU
    let V : Set S := (fun z : S => u * z) ⁻¹' U
    have hv : IsOpen V := hu.preimage (continuous_const.mul continuous_id)
    have h1 : 1 ∈ V := by simpa [V] using hmem
    obtain ⟨A, J, B, ha, hA, hB, hsub⟩ := subgroup_cylinder S hv h1
    let p : S →* R × (J → D) :=
      { toFun := fun x => (x.val.1, fun i => x.val.2 i)
        map_one' := rfl, map_mul' := fun _ _ => rfl }
    let T : Set (R × (J → D)) := A ×ˢ (univ : Set J).pi (fun i : J => B i)
    have ht : IsOpen T := ha.prod (isOpen_set_pi finite_univ (fun i _ => (hB i i.property).1))
    have hT : 1 ∈ T := ⟨hA, fun i _ => (hB i i.property).2⟩
    obtain ⟨C, hC, hcover⟩ := small_left_cover p T ht hT
    refine ⟨(fun c : S => c * u⁻¹) '' C, hC.image _, ?_⟩
    intro g
    obtain ⟨c, hc, hz⟩ := hcover g
    refine ⟨c * u⁻¹, mem_image_of_mem _ hc, u * (c⁻¹ * g), ?_, ?_⟩
    · exact hsub _ hz.1 (fun i hi => hz.2 ⟨i, hi⟩ (mem_univ _))
    · simp [mul_assoc]
  intro U hu hU
  obtain ⟨C, hC, hcover⟩ := left U hu hU
  obtain ⟨D, hD, hcover'⟩ := left ((fun z : S => z⁻¹) ⁻¹' U)
    (hu.preimage continuous_inv) (by
      obtain ⟨u, hu⟩ := hU
      exact ⟨u⁻¹, by simpa using hu⟩)
  refine ⟨C ∪ (fun x : S => x⁻¹) '' D, hC.union (hD.image _), ?_, ?_⟩
  · intro g
    obtain ⟨c, hc, u, hu, h⟩ := hcover g
    exact ⟨c, Or.inl hc, u, hu, h⟩
  · intro g
    obtain ⟨c, hc, u, hu, h⟩ := hcover' g⁻¹
    refine ⟨c⁻¹, Or.inr (mem_image_of_mem _ hc), u⁻¹, hu, ?_⟩
    simpa using congrArg Inv.inv h

end Product



lemma feathered_one {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (h : IsFeathered H) :
    ∃ K : Set H, (1 : H) ∈ K ∧ IsCompact K ∧ ∃ W : ℕ → Set H,
      (∀ n, IsOpen (W n) ∧ K ⊆ W n) ∧
      ∀ V : Set H, IsOpen V → K ⊆ V → ∃ n, W n ⊆ V := by
  obtain ⟨K, ⟨p, hp⟩, hK, W, hW, hbase⟩ := h
  let e := Homeomorph.mulLeft p
  refine ⟨e ⁻¹' K, ?_, e.isClosedEmbedding.isCompact_preimage hK, fun n => e ⁻¹' W n,
    fun n => ⟨(hW n).1.preimage e.continuous, preimage_mono (hW n).2⟩, ?_⟩
  · change p * 1 ∈ K
    simpa using hp
  · intro V hV hsub
    obtain ⟨n, hn⟩ := hbase (e '' V) (e.isOpenMap _ hV) (by
      intro y hy
      exact ⟨e.symm y, hsub (by simpa using hy), e.apply_symm_apply y⟩)
    exact ⟨n, fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hn hx
      exact e.injective hxy ▸ hy⟩

lemma open_fiber {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [DiscreteTopology Z] {g : X × Y → Z} (hg : Continuous g) (x : X) :
    IsOpen {x' : X | (fun y => g (x', y)) = fun y => g (x, y)} := by
  have hconst : Continuous (fun p : X × Y => g (x, p.2)) :=
    hg.comp (continuous_const.prodMk continuous_snd)
  have ho : IsOpen {p : X × Y | g p = g (x, p.2)} := by
    let B : Set (Z × Z) := {q | q.1 = q.2}
    exact (isOpen_discrete B).preimage (hg.prodMk hconst)
  have hclosed := isClosedMap_fst_of_compactSpace _ ho.isClosed_compl
  convert hclosed.isOpen_compl using 1
  ext z
  simp only [mem_ofPred_eq, funext_iff, mem_compl_iff, mem_image, not_exists, not_and,
    Prod.forall]
  constructor
  · intro h y a ha b
    subst y
    exact ha (h a)
  · intro h y
    exact not_not.mp fun hn => h z y hn rfl

/-- Near a compact set, a continuous family on a compact domain has finitely many
values as functions when the codomain is discrete. -/
lemma finite_fibers_near_compact {H Y Z : Type*} [TopologicalSpace H] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace Z] [DiscreteTopology Z]
    {T : Set H} (hT : IsClosed T) {K : Set H} (hK : IsCompact K)
    (g : T × Y → Z) (hg : Continuous g) :
    ∃ (V : Set H) (F : Set (Y → Z)), IsOpen V ∧ K ⊆ V ∧ F.Finite ∧
      ∀ t : T, t.val ∈ V → (fun y => g (t, y)) ∈ F := by
  let K' : Set T := Subtype.val ⁻¹' K
  have hval : IsClosedEmbedding (Subtype.val : T → H) :=
    ⟨IsEmbedding.subtypeVal, by rw [Subtype.range_coe_subtype]; exact hT⟩
  have hK' : IsCompact K' := hval.isCompact_preimage hK
  let W (x : T) : Set T := {z | (fun y => g (z, y)) = fun y => g (x, y)}
  have ho (x : T) : IsOpen (W x) := open_fiber hg x
  obtain ⟨s, _, hs, hcov⟩ := hK'.elim_finite_subcover_image (b := K') (fun x _ => ho x)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, rfl⟩)
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp (isOpen_iUnion (fun x : s => ho x))
  have hcover : ∀ x ∈ K', x.val ∈ U := by
    intro x hx
    change x ∈ Subtype.val ⁻¹' U
    rw [he]
    obtain ⟨y, hy, hm⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hm⟩
  refine ⟨U ∪ Tᶜ, (fun x : T => fun y => g (x, y)) '' s,
    hU.union hT.isOpen_compl, ?_, hs.image _, ?_⟩
  · intro x hx
    by_cases ht : x ∈ T
    · exact Or.inl (hcover ⟨x, ht⟩ hx)
    · exact Or.inr ht
  · intro x hx
    have hm : x ∈ Subtype.val ⁻¹' U := hx.resolve_right (fun h => h x.property)
    rw [he] at hm
    obtain ⟨y, hy⟩ := mem_iUnion.mp hm
    exact ⟨y.val, y.property, hy.symm⟩


def rationalStep (n : ℕ) : ℚ := ((n : ℚ) + 1)⁻¹

def step (i : Index) (n : ℕ) : Multiplicative ℝ :=
  Multiplicative.ofAdd (rationalStep n • basis i)

lemma coef_step_self (i : Index) (n : ℕ) :
    coef i (step i n) = Multiplicative.ofAdd (rationalStep n) := by
  classical
  change basis.coord i (rationalStep n • basis i) = rationalStep n
  simp [Module.Basis.coord_apply, basis.repr_self]

lemma coef_step_ne {i j : Index} (h : i ≠ j) (n : ℕ) :
    coef j (step i n) = 1 := by
  classical
  change basis.coord j (rationalStep n • basis i) = 0
  simp [Module.Basis.coord_apply, basis.repr_self, h]

lemma step_tendsto (i : Index) : Tendsto (step i) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => rationalStep n • basis i) atTop (𝓝 (0 : ℝ))
  simpa [rationalStep, one_div, Rat.smul_def] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (basis i)

lemma coef_step_injective (i : Index) : Function.Injective (fun n => coef i (step i n)) := by
  intro n m h
  change coef i (step i n) = coef i (step i m) at h
  rw [coef_step_self, coef_step_self] at h
  change ((n : ℚ) + 1)⁻¹ = ((m : ℚ) + 1)⁻¹ at h
  have h' := inv_injective h
  exact Nat.cast_injective (add_right_cancel h')

lemma no_feathered_injection {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (hH : IsFeathered H) (f : Countergroup →* H) (hf : Continuous f)
    (hfi : Function.Injective f) : False := by
  classical
  obtain ⟨K, h1, hK, W, hW, hbase⟩ := feathered_one hH
  have hpre (n : ℕ) : (1 : Countergroup) ∈ f ⁻¹' W n := by
    simpa using (hW n).2 h1
  choose A J B ha hA hB hsub using fun n =>
    subgroup_cylinder countergroup ((hW n).1.preimage hf) (hpre n)
  have hcount : (⋃ n, (↑(J n) : Set Index)).Countable :=
    countable_iUnion (fun n => (J n).countable_toSet)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ n, (↑(J n) : Set Index) := by
    by_contra! hall
    exact index_uncountable (countable_univ_iff.mp (hcount.mono (fun x _ => hall x)))
  have hstep (n : ℕ) : ∀ᶠ m in atTop, f (liftReal (step i m)) ∈ W n := by
    filter_upwards [(step_tendsto i).eventually_mem ((ha n).mem_nhds (hA n))] with m hm
    apply hsub n (liftReal (step i m)) hm
    intro j hj
    have hij : i ≠ j := by
      rintro rfl
      exact hi (mem_iUnion.mpr ⟨n, hj⟩)
    change SemidirectProduct.inr (coef j (step i m)) ∈ B n j
    rw [coef_step_ne hij, map_one]
    exact (hB n j hj).2
  -- Conjugation of the compact base extends to the closure of the real lifts.
  let T : Set H := closure (range (f ∘ liftReal))
  let e : Base → H := f ∘ base
  have he : Continuous e := hf.comp continuous_base
  have hei : Function.Injective e := hfi.comp injective_base
  have hE : IsClosedEmbedding e := he.isClosedEmbedding hei
  let u (p : T × Base) : H := p.1.val * e p.2 * p.1.val⁻¹
  have hu : Continuous u :=
    ((continuous_subtype_val.comp continuous_fst).mul (he.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).inv
  have hur (p : T × Base) : u p ∈ range e := by
    let Z : Set H := (fun x : H => x * e p.2 * x⁻¹) ⁻¹' range e
    have hZ : IsClosed Z := hE.isClosed_range.preimage
      ((continuous_id.mul continuous_const).mul continuous_inv)
    have hs : range (f ∘ liftReal) ⊆ Z := by
      rintro _ ⟨r, rfl⟩
      refine ⟨fun j => shift (coef j r) (p.2 j), ?_⟩
      change f (base _) = f (liftReal r) * f (base p.2) * (f (liftReal r))⁻¹
      rw [← map_inv, ← map_mul, ← map_mul, conjugate_liftReal]
    exact hZ.closure_subset (closure_mono hs p.1.property)
  let d (p : T × Base) : Base := Classical.choose (hur p)
  have hd (p : T × Base) : e (d p) = u p := Classical.choose_spec (hur p)
  have hdc : Continuous d := hE.isEmbedding.continuous_iff.mpr (by
    change Continuous (fun p => e (d p))
    simpa only [hd] using hu)
  let g (p : T × Base) : Bit := d p i 1
  have hg : Continuous g :=
    (continuous_apply (1 : DiscreteRat)).comp ((continuous_apply i).comp hdc)
  obtain ⟨V, F, hV, hKV, hF, hmem⟩ :=
    finite_fibers_near_compact (T := T) isClosed_closure hK g hg
  obtain ⟨n, hn⟩ := hbase V hV hKV
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hstep n)
  let q (m : ℕ) : T := ⟨f (liftReal (step i m)), subset_closure (mem_range_self (step i m))⟩
  have hformula (m : ℕ) (a : Base) : g (q m, a) = a i (coef i (step i m)) := by
    have hda : d (q m, a) = fun j => shift (coef j (step i m)) (a j) := by
      apply hei
      rw [hd]
      change f (liftReal (step i m)) * f (base a) * (f (liftReal (step i m)))⁻¹ = f (base _)
      rw [← map_inv, ← map_mul, ← map_mul, conjugate_liftReal]
    change d (q m, a) i 1 = a i (coef i (step i m))
    rw [hda]
    change a i (1 * coef i (step i m)) = _
    rw [one_mul]
  let orbit (m : ℕ) : Base → Bit := fun a => g (q (m + k), a)
  have hinj : Function.Injective orbit := by
    intro m l heq
    have hc : coef i (step i (m + k)) = coef i (step i (l + k)) := by
      by_contra hne
      let a : Base := fun _ x => if x = coef i (step i (m + k)) then
        Multiplicative.ofAdd (1 : ZMod 2) else 1
      have h := congrFun heq a
      change g (q (m + k), a) = g (q (l + k), a) at h
      rw [hformula, hformula] at h
      simp [a, Ne.symm hne] at h
    exact Nat.add_right_cancel (coef_step_injective i hc)
  have hs : range orbit ⊆ F := by
    rintro _ ⟨m, rfl⟩
    exact hmem (q (m + k)) (hn (hk _ (Nat.le_add_left k m)))
  exact (infinite_range_of_injective hinj) (hF.subset hs)

end Mo277243

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277243.main) := by
  intro h
  obtain ⟨H, hgrp, htop, hprop, hT2, hH, f, hf, hfi⟩ :=
    h Mo277243.Countergroup (Mo277243.subgroup_omega_narrow Mo277243.countergroup)
      Mo277243.weakly_feathered
  exact Mo277243.no_feathered_injection hH f hf hfi
