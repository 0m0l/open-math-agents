import OMAStatements.S_mo_322947

-- Problem: mo-322947
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The bonding maps may be arbitrary continuous maps. Use finite lists of
-- real coordinates and one extra real variable to enforce realizability.
-- This works even without the isometry hypothesis.

open CategoryTheory CategoryTheory.Limits Topology Filter Set
open scoped Manifold ContDiff
noncomputable section
universe u
namespace Tower322947

-- A nonzero persistent error forces an impossible infinite descent.
lemma tail_zero (e t : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hm : Monotone e)
    (ht : ∀ n, t n = min ((n : ℝ) * e n) 1 * (1 + |t (n+1)|)) :
    ∀ n, e n = 0 ∧ t n = 0 := by
  have hp (n : ℕ) : 0 ≤ t n := by
    rw [ht n]
    exact mul_nonneg (le_min (mul_nonneg (by positivity) (he n)) zero_le_one) (by positivity)
  intro n
  have h : e n = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (he n) (Ne.symm hn)
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / e n)
    let m := max n k
    have hs (i : ℕ) : t (m+i) = 1 + t (m+i+1) := by
      have hle : 1 ≤ ((m+i : ℕ) : ℝ) * e (m+i) :=
        ((div_lt_iff₀ hpos).mp hk).le.trans
          (mul_le_mul (Nat.cast_le.mpr (by unfold m; omega)) (hm (by unfold m; omega))
            (he n) (by positivity))
      rw [ht (m+i), min_eq_right hle, one_mul, abs_of_nonneg (hp _)]
    have hb (i : ℕ) : (i : ℝ) + t (m+i) = t m := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, Nat.cast_succ]
        linarith [hs i]
    obtain ⟨i,hi⟩ := exists_nat_gt (t m)
    linarith [hb i, hp (m+i)]
  exact ⟨h, by rw [ht n, h]; simp⟩

-- Peak at infinity, then use the reciprocal of the difference from the peak.
lemma proper_real (X : Type u) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] : ∃ p : X → ℝ, IsProperMap p := by
  let a : OnePoint X := OnePoint.infty
  have ha : IsGδ ({a} : Set (OnePoint X)) := by
    obtain ⟨K,hK,h⟩ := isSigmaCompact_range (OnePoint.continuous_coe (X := X))
    rw [show ({a} : Set (OnePoint X)) = (⋃ n, K n)ᶜ by rw [h, OnePoint.compl_range_coe], compl_iUnion]
    exact IsGδ.iInter fun n => (hK n).isClosed.isOpen_compl.isGδ
  obtain ⟨f,hf,-⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    isCompact_singleton ha isClosed_empty (disjoint_empty _)
  have hfa : f a = 1 := show a ∈ f ⁻¹' {1} by rw [← hf]; exact rfl
  have hne (x : X) : f (x : OnePoint X) - 1 ≠ 0 := by
    intro h
    have hx : (x : OnePoint X) ∈ f ⁻¹' {1} := sub_eq_zero.mp h
    rw [← hf] at hx
    exact OnePoint.coe_ne_infty x hx
  refine ⟨fun x => (f (x : OnePoint X) - 1)⁻¹, isProperMap_iff_tendsto_cocompact.mpr
    ⟨((f.continuous.comp OnePoint.continuous_coe).sub continuous_const).inv₀ hne, ?_⟩⟩
  have ht : Tendsto ((↑) : X → OnePoint X) (cocompact X) (𝓝 a) := by
    rw [show a = OnePoint.infty from rfl, OnePoint.nhds_infty_eq]
    exact (tendsto_map.mono_left cocompact_le_coclosedCompact).mono_right le_sup_left
  rw [← Metric.cobounded_eq_cocompact]
  apply tendsto_inv₀_nhdsNE_zero.comp (f := fun x : X => f (x : OnePoint X) - 1)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hne⟩
  simpa [hfa] using ((f.continuous.tendsto a).comp ht).sub (tendsto_const_nhds (x := (1 : ℝ)))

abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
abbrev Level (n : ℕ) := Vec n × ℝ

def cut (n : ℕ) (v : Vec (n+1)) : Vec n := fun i => v i.castSucc

section
variable {X : Type u} (f : ℕ → X → ℝ)

def coords (n : ℕ) (x : X) : Vec n := fun i => f i.val x

def point (n : ℕ) (x : X) : Level n := (coords f n x, 0)

-- The first coordinates are simply truncated. The last coordinate is
-- forced to vanish on true prefixes and to grow backwards on bad ones.
def bond (n : ℕ) (z : Level (n+1)) : Level n :=
  let v := cut n z.1
  (v, min ((n : ℝ) * Metric.infDist v (range (coords f n))) 1 * (1 + |z.2|))

lemma bond_cont (n : ℕ) : Continuous (bond f n) := by
  have h : Continuous (fun z : Level (n+1) => cut n z.1) :=
    continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_fst
  exact h.prodMk (((continuous_const.mul
    ((Metric.continuous_infDist_pt _).comp h)).min continuous_const).mul
      (continuous_const.add continuous_snd.abs))

lemma bond_point (n : ℕ) (x : X) : bond f n (point f (n+1) x) = point f n x := by
  have h : cut n (coords f (n+1) x) = coords f n x := rfl
  simp [bond, point, h, Metric.infDist_zero_of_mem (mem_range_self x)]

variable [TopologicalSpace X]

lemma proper_coords (hc : ∀ i, Continuous (f i)) (hp : IsProperMap (f 0)) (n : ℕ) :
    IsProperMap (coords f n) :=
  isProperMap_of_comp_of_t2 (continuous_pi fun i => hc i.val)
    (continuous_apply (0 : Fin (n+1))) hp

-- Truncation contracts the sup metric. Thus the distances to the realized
-- prefixes increase along a thread, and tail_zero applies. Properness now
-- gives a nested sequence of nonempty compact fibers.
lemma realize [Nonempty X] (hc : ∀ i, Continuous (f i)) (hp : IsProperMap (f 0))
    (z : ∀ n, Level n) (hz : ∀ n, bond f n (z (n+1)) = z n) :
    ∃ x, ∀ n, point f n x = z n := by
  let e (n : ℕ) := Metric.infDist (z n).1 (range (coords f n))
  have hcut (n : ℕ) : cut n (z (n+1)).1 = (z n).1 := congrArg Prod.fst (hz n)
  have hm : Monotone e := by
    apply monotone_nat_of_le_succ
    intro n
    apply (Metric.le_infDist (range_nonempty (coords f (n+1)))).mpr
    rintro _ ⟨x,rfl⟩
    refine (Metric.infDist_le_dist_of_mem (mem_range_self (f := coords f n) x)).trans ?_
    rw [← hcut n]
    exact (dist_pi_le_iff dist_nonneg).mpr fun i =>
      dist_le_pi_dist (z (n+1)).1 (coords f (n+1) x) i.castSucc
  have ht := tail_zero e (fun n => (z n).2) (fun _ => Metric.infDist_nonneg) hm
    (fun n => by dsimp [e]; rw [← hcut n]; exact (congrArg Prod.snd (hz n)).symm)
  let S (n : ℕ) := coords f n ⁻¹' {(z n).1}
  have hsub (n : ℕ) : S (n+1) ⊆ S n := by
    intro x hx
    exact (congrArg (cut n) (show coords f (n+1) x = _ from hx)).trans (hcut n)
  have hmem (n : ℕ) : (S n).Nonempty := by
    have h := (Metric.mem_closure_iff_infDist_zero (range_nonempty (coords f n))).mpr (ht n).1
    rw [(proper_coords f hc hp n).isClosedMap.isClosed_range.closure_eq] at h
    exact h
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hsub hmem
    ((proper_coords f hc hp 0).isCompact_preimage isCompact_singleton)
    (fun n => isClosed_singleton.preimage (proper_coords f hc hp n).continuous)
  exact ⟨x, fun n => Prod.ext (mem_iInter.mp hx n) (ht n).2.symm⟩

end

open OMA.S_mo_322947

-- Transport addition through a global chart and quotient by the trivial subgroup.
lemma homogeneous_euclidean {L : Type u} [TopologicalSpace L] [T2Space L]
    [SecondCountableTopology L] {d : ℕ} (e : L ≃ₜ EuclideanSpace ℝ (Fin d)) :
    IsHomogeneousManifold (X := L) := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  letI : Group L := (e.toEquiv.trans Multiplicative.ofAdd).group
  letI := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  haveI : IsManifold I ∞ L := e.toOpenPartialHomeomorph.isManifold_singleton rfl
  have he : ContMDiff I I ∞ e :=
    contMDiffOn_univ.mp (contMDiffOn_chart (x := (1 : L)) (I := I) (n := ∞))
  have hi : ContMDiff I I ∞ e.symm :=
    contMDiffOn_univ.mp (contMDiffOn_chart_symm (x := (1 : L)) (I := I) (n := ∞))
  haveI : ContMDiffMul I ∞ L := by
    constructor
    exact hi.comp ((he.comp contMDiff_fst).add (he.comp contMDiff_snd))
  haveI : LieGroup I ∞ L := by
    constructor
    exact hi.comp he.neg
  haveI : ContinuousMul L :=
    ⟨(ContMDiffMul.contMDiff_mul (I := I) (n := ∞)).continuous⟩
  refine ⟨d, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ‹IsManifold I ∞ L›, ‹LieGroup I ∞ L›, ⊥, isClosed_singleton, ?_⟩
  refine ⟨QuotientGroup.quotientBot.toEquiv.symm.toHomeomorphOfContinuousOpen ?_ ?_⟩
  · exact QuotientGroup.continuous_mk
  · exact QuotientGroup.isOpenMap_coe

lemma homogeneous_level (n : ℕ) :
    IsHomogeneousManifold (X := ULift.{u} (Level n)) := by
  let b := (Module.finBasis ℝ (Level n)).equivFun.toContinuousLinearEquiv
  exact homogeneous_euclidean (Homeomorph.ulift.trans
    (b.trans (EuclideanSpace.equiv _ ℝ).symm).toHomeomorph)

section
variable {X : Type u} [TopologicalSpace X] (f : ℕ → X → ℝ)

def space (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Level n))

def arrow (n : ℕ) : space.{u} (n+1) ⟶ space.{u} n :=
  TopCat.ofHom ⟨fun z => ULift.up (bond f n z.down),
    continuous_uliftUp.comp ((bond_cont f n).comp continuous_uliftDown)⟩

def diagram : ℕᵒᵖ ⥤ TopCat.{u} := Functor.ofOpSequence (X := space.{u}) (arrow f)

def leg (hc : ∀ i, Continuous (f i)) (n : ℕ) : TopCat.of X ⟶ space.{u} n :=
  TopCat.ofHom ⟨fun x => ULift.up (point f n x),
    continuous_uliftUp.comp ((continuous_pi fun i : Fin (n+1) => hc i.val).prodMk continuous_const)⟩

def towerCone (hc : ∀ i, Continuous (f i)) : Cone (diagram f) where
  pt := TopCat.of X
  π := NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj (TopCat.of X))
    (G := diagram f) (leg f hc) (by
      intro n
      unfold diagram
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      ext x
      exact congrArg ULift.up (bond_point f n x).symm)

def read (n : ℕ) (y : (limit (diagram f) : TopCat.{u})) : Level n :=
  ((limit.π (diagram f) (Opposite.op n)) y : ULift.{u} (Level n)).down

lemma read_cont (n : ℕ) : Continuous (read f n) :=
  continuous_uliftDown.comp (limit.π (diagram f) (Opposite.op n)).hom.continuous

lemma read_bond (y : (limit (diagram f) : TopCat.{u})) (n : ℕ) :
    bond f n (read f (n+1) y) = read f n y := by
  have h := limit.w_apply (diagram f) (homOfLE (n.le_add_right 1)).op y
  unfold diagram at h
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact congrArg ULift.down h

lemma read_inj : Function.Injective (fun y n => read f n y) := by
  intro y z h
  apply Concrete.limit_ext (diagram f)
  intro j
  exact ULift.ext _ _ (congrFun h j.unop)

lemma limit_homeo [Nonempty X] (hc : ∀ i, Continuous (f i)) (hp : IsProperMap (f 0))
    (hsep : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    Nonempty (X ≃ₜ (limit (diagram f) : TopCat.{u})) := by
  let g : X → (limit (diagram f) : TopCat.{u}) := limit.lift (diagram f) (towerCone f hc)
  have hg : Continuous g := (limit.lift (diagram f) (towerCone f hc)).hom.continuous
  have hgπ (x : X) (n : ℕ) : read f n (g x) = point f n x :=
    congrArg ULift.down (limit.lift_π_apply (towerCone f hc) (Opposite.op n) x)
  have hinj : Function.Injective g := by
    intro x y h
    apply hsep
    intro i
    have hi := (hgπ x i).symm.trans ((congrArg (read f i) h).trans (hgπ y i))
    exact congrArg (fun z : Level i => z.1 (Fin.last i)) hi
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := realize f hc hp (fun n => read f n y) (read_bond f y)
    exact ⟨x, read_inj f (funext fun n => (hgπ x n).trans (hx n))⟩
  haveI : T2Space (limit (diagram f) : TopCat.{u}) :=
    T2Space.of_injective_continuous (read_inj f) (continuous_pi (read_cont f))
  have hpr : IsProperMap g := by
    apply isProperMap_of_comp_of_t2 hg ((continuous_apply (0 : Fin 1)).comp (read_cont f 0).fst)
    convert hp using 1
    funext x
    exact congrArg (fun z : Level 0 => z.1 0) (hgπ x 0)
  exact ⟨(Equiv.ofBijective g ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed hg hpr.isClosedMap⟩
end

lemma parameters (X : Type u) [MetricSpace X] [LocallyCompactSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] :
    ∃ f : ℕ → X → ℝ, (∀ i, Continuous (f i)) ∧ IsProperMap (f 0) ∧
      ∀ x y, (∀ i, f i x = f i y) → x = y := by
  obtain ⟨p,hp⟩ := proper_real X
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq X
  let f : ℕ → X → ℝ
    | 0 => p
    | i+1 => fun x => dist x (a i)
  refine ⟨f, ?_, hp, ?_⟩
  · rintro (_ | i)
    · exact hp.continuous
    · exact continuous_id.dist continuous_const
  · intro x y h
    have he : (fun z => dist x z) = (fun z => dist y z) :=
      ha.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
        (funext fun i => h (i+1))
    exact dist_eq_zero.mp ((congrFun he y).trans (dist_self _))

end Tower322947

open Tower322947

theorem OMA.solution : type_of% @OMA.S_mo_322947.main := by
  intro X _ _ _ _ _
  obtain ⟨f,hc,hp,hsep⟩ := parameters X
  obtain ⟨e⟩ := limit_homeo f hc hp hsep
  let E := (ULift.orderIso (α := ℕ)).equivalence.op
  refine ⟨ULift ℕ, inferInstance, inferInstance, inferInstance, E.functor ⋙ diagram f,
    fun j => homogeneous_level (E.functor.obj j).unop, ?_⟩
  exact ⟨e.trans (TopCat.homeoOfIso (HasLimit.isoOfEquivalence
    (F := E.functor ⋙ diagram f) (G := diagram f) E (Iso.refl _)).symm)⟩

