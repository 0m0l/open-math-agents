import OMAStatements.S_mo_293326
import Mathlib

open CategoryTheory Limits TopRep ContinuousCohomology ContRepresentation OMA.S_mo_293326
universe u
namespace OMA

lemma tm_inj {A B : TopModuleCat.{u} ℤ} (f : A ⟶ B) [Mono f] : Function.Injective f := by
  apply (injective_iff_map_eq_zero f.hom).mpr
  intro x hx
  have h : TopModuleCat.kerι f = 0 := (cancel_mono f).mp (by simp)
  exact DFunLike.congr_fun (congrArg TopModuleCat.Hom.hom h) ⟨x, hx⟩

lemma tm_surj {A B : TopModuleCat.{u} ℤ} (f : A ⟶ B) [Epi f] : Function.Surjective f := by
  intro y
  have h : TopModuleCat.cokerπ f = 0 := (cancel_epi f).mp (by simp)
  have e : Submodule.mkQ f.hom.range y = 0 := DFunLike.congr_fun (congrArg TopModuleCat.Hom.hom h) y
  exact (Submodule.Quotient.mk_eq_zero _).mp e

lemma fin_order {A : Type*} [AddMonoid A] {a : A} {n : ℕ} (hn : 0 < n) (h : n • a = 0) : IsOfFinAddOrder a := by
  apply addOrderOf_ne_zero_iff.mp
  intro e
  exact (addOrderOf_eq_zero_iff'.mp e n hn) h

lemma cm_disc {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [AddCommGroup Y] [IsTopologicalAddGroup Y] [DiscreteTopology Y] : DiscreteTopology C(X, Y) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := X) (isOpen_discrete ({0} : Set Y))
  convert h using 1
  ext f
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.range_subset_iff, ContinuousMap.ext_iff, ContinuousMap.zero_apply]

lemma cm_tors {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [AddCommGroup Y] [IsTopologicalAddGroup Y] [DiscreteTopology Y] (h : IsAddTorsion Y) :
    IsAddTorsion C(X, Y) := by
  classical
  intro f
  have hf : (Set.range f).Finite := (isCompact_range f.continuous).finite (by exact ⟨inferInstance⟩)
  let n := ∏ y ∈ hf.toFinset, addOrderOf y
  refine fin_order (n := n) (Finset.prod_pos (fun y _ => (h y).addOrderOf_pos)) ?_
  ext x
  simp only [ContinuousMap.nsmul_apply, ContinuousMap.zero_apply]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  exact Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr ⟨x, rfl⟩)

lemma res_tors {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (M : TopRep.{u, 0, u} ℤ G) [DiscreteTopology M.V]
    (h : IsAddTorsion M.V) (n : ℕ) :
    DiscreteTopology (resolutionX M n).V ∧ IsAddTorsion (resolutionX M n).V := by
  induction n with
  | zero => exact ⟨inferInstance, h⟩
  | succ n ih =>
    have := ih.1
    exact ⟨cm_disc, cm_tors ih.2⟩

def cochainInclusion {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : TopRep.{u, 0, u} ℤ G) (n : ℕ) : (M.homogeneousCochains.X n) →+ (resolutionX M (n+1)).V where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coh_tors {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (M : TopRep.{u, 0, u} ℤ G) [DiscreteTopology M.V]
    (h : IsAddTorsion M.V) (n : ℕ) : IsAddTorsion (continuousCohomology n M) := by
  have ht := (res_tors M h (n+1)).2
  have hc : IsAddTorsion (M.homogeneousCochains.X n) := fun x =>
    (Subtype.val_injective.isOfFinAddOrder_iff (f := cochainInclusion M n)).mp (ht x.val)
  intro y
  obtain ⟨x, rfl⟩ := tm_surj (π M n) y
  let f := (M.homogeneousCochains.iCycles n).hom.toLinearMap.toAddMonoidHom
  have hi : Function.Injective f := tm_inj (M.homogeneousCochains.iCycles n)
  exact (π M n).hom.toLinearMap.toAddMonoidHom.isOfFinAddOrder (hi.isOfFinAddOrder_iff.mp (hc (f x)))

abbrev QZ := AddCircle (1 : ℚ)

lemma qz_tors : IsAddTorsion QZ := by
  have : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  intro a
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective a
  apply addOrderOf_pos_iff.mp
  change 0 < addOrderOf (↑q : QZ)
  have e := AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q)
  rw [Rat.cast_id, mul_one] at e
  rw [e]
  exact Rat.den_pos q

lemma tors_embed (A : Type u) [AddCommGroup A] (h : IsAddTorsion A) : IsSubgroupOf TorsionDivisible A := by
  classical
  have : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  have : DivisibleBy QZ ℕ := AddGroup.divisibleByNatOfDivisibleByInt QZ
  let P := CharacterModule A → QZ
  let S := AddCommGroup.torsion P
  have ht : IsAddTorsion S := fun x =>
    (Subtype.val_injective.isOfFinAddOrder_iff (f := S.subtype)).mp x.property
  have d (n : ℕ) (hn : n ≠ 0) : Function.Surjective (fun x : S => n • x) := by
    intro x
    obtain ⟨y, hy⟩ := DivisibleBy.surjective_smul P ℕ hn x.val
    have hxy : IsOfFinAddOrder y := by
      refine fin_order (n := addOrderOf x.val * n)
        (Nat.mul_pos ((x.property : IsOfFinAddOrder x.val).addOrderOf_pos) (Nat.pos_of_ne_zero hn)) ?_
      change n • y = x.val at hy
      rw [mul_smul, hy, addOrderOf_nsmul_eq_zero]
    exact ⟨⟨y, hxy⟩, Subtype.ext hy⟩
  let f : A →+ P := {
    toFun := fun a c => c a
    map_zero' := by funext c; exact map_zero c
    map_add' a b := by funext c; exact map_add c a b }
  let g : A →+ S := f.codRestrict S (fun a => f.isOfFinAddOrder (h a))
  refine ⟨S, inferInstance, ⟨ht, d⟩, g, (injective_iff_map_eq_zero g).mpr ?_⟩
  intro a e
  exact CharacterModule.eq_zero_of_character_apply (fun c => congrFun (congrArg Subtype.val e) c)

abbrev DQZ := ULift.{0} QZ

lemma neg_fail : ¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible := by
  classical
  letI : TopologicalSpace DQZ := ⊥
  have : DiscreteTopology DQZ := ⟨rfl⟩
  have : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  have : DivisibleBy QZ ℕ := AddGroup.divisibleByNatOfDivisibleByInt QZ
  let G := ULift.{0} ℤˣ
  let ρ : ContRepresentation ℤ G DQZ := .ofMonoidHom {
    toFun := fun g => (g.down.val : ℤ) • (ContinuousLinearMap.id ℤ DQZ)
    map_one' := by change (1 : ℤ) • _ = _; rw [one_smul]; rfl
    map_mul' := by
      intro g k
      apply ContinuousLinearMap.ext
      intro x
      change (g.down.val * k.down.val : ℤ) • x = g.down.val • (k.down.val • x)
      exact mul_smul _ _ _ }
  let M := TopRep.of ρ
  have act (g : G) (x : DQZ) : ρ g x = (g.down.val : ℤ) • x := rfl
  intro H
  have hc : Continuous (fun p : G × M => M.ρ p.1 p.2) := continuous_of_discreteTopology
  have hm : TorsionDivisible M := by
    refine ⟨fun x => ?_, fun n hn => DivisibleBy.surjective_smul DQZ ℕ hn⟩
    let f : DQZ →+ QZ := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact (ULift.down_injective.isOfFinAddOrder_iff (f := f)).mp (qz_tors x.down)
  obtain ⟨_, dv⟩ := H G M hc hm 0
  let e := ContinuousCohomology.zeroIso M
  have ht (x : ρ.invariants) : (2 : ℕ) • x = 0 := by
    have hx := x.property (ULift.up (-1) : G)
    change ρ _ x.val = x.val at hx
    rw [act] at hx
    have hx' : -x.val = x.val := by simpa using hx
    apply Subtype.ext
    change (2 : ℕ) • x.val = 0
    exact (two_nsmul _).trans ((congrArg (x.val + ·) hx'.symm).trans (add_neg_cancel _))
  let a : DQZ := ULift.up ((1 / 2 : ℚ) : QZ)
  have ha : addOrderOf a.down = 2 := by
    simpa [a] using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := 1 / 2))
  have ha2 : (2 : ℕ) • a = 0 := by
    apply ULift.down_injective
    change (2 : ℕ) • a.down = 0
    rw [← ha, addOrderOf_nsmul_eq_zero]
  let a' : ρ.invariants := ⟨a, fun g => by
    rw [act]
    rcases Int.units_eq_one_or g.down with he | he
    · simp [he]
    · rw [he]
      simpa only [Units.val_neg, Units.val_one, neg_one_zsmul] using
        (neg_eq_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using ha2) : -a = a)⟩
  obtain ⟨y, hy⟩ := dv 2 (by decide) (e.inv a')
  have hh := congrArg e.hom hy
  change e.hom.hom (2 • y) = e.hom.hom (e.inv a') at hh
  rw [map_nsmul] at hh
  have he : e.hom (e.inv a') = a' := by simp
  change (2 : ℕ) • e.hom y = e.hom (e.inv a') at hh
  rw [ht, he] at hh
  have hz : a.down = 0 := (congrArg (fun x : ρ.invariants => x.val.down) hh).symm
  rw [hz, addOrderOf_zero] at ha
  omega

abbrev F2 := ZMod 2
abbrev GG := ℕ → Multiplicative F2
abbrev GM : TopRep.{0, 0, 0} ℤ GG := TopRep.of (ContRepresentation.trivial ℤ GG F2)

lemma d01 (s : GM.homogeneousCochains.X 0) (x y : GG) :
    (((GM.homogeneousCochains.d 0 1).hom s).val x y : F2) = s.val y - s.val x := by
  rw [homogeneousCochains.d_apply]
  rfl

lemma d12 (s : GM.homogeneousCochains.X 1) (x y z : GG) :
    (((GM.homogeneousCochains.d 1 2).hom s).val x y z : F2) =
      s.val y z - (s.val x z - s.val x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

lemma d01_zero : GM.homogeneousCochains.d 0 1 = 0 := by
  ext s : 2
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  change ((GM.homogeneousCochains.d 0 1).hom s).val x y = 0
  rw [d01, sub_eq_zero]
  have hs (g : GG) := congrArg (fun f : C(GG, F2) => f g) (s.property g)
  simp only [coind₁_apply_apply, inv_mul_cancel, trivial_apply] at hs
  exact (hs y).symm.trans (hs x)

abbrev coord (n : ℕ) (x : GG) : F2 := (x n).toAdd

lemma coord_mul (n : ℕ) (x y : GG) : coord n (x * y) = coord n x + coord n y := rfl

lemma coord_cont (n : ℕ) : Continuous (coord n) := continuous_apply n

def cw (n : ℕ) : C(GG, C(GG, F2)) :=
  ContinuousMap.curry ⟨fun p => coord n p.2 - coord n p.1,
    ((coord_cont n).comp continuous_snd).sub ((coord_cont n).comp continuous_fst)⟩

lemma cw_apply (n : ℕ) (x y : GG) : cw n x y = coord n y - coord n x := rfl

def co (n : ℕ) : GM.homogeneousCochains.X 1 := ⟨cw n, by
  intro g
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  change ((GM.ρ.coind₁.coind₁) g (cw n)) x y = cw n x y
  simp only [coind₁_apply_apply, trivial_apply, cw_apply, coord_mul]
  abel⟩

lemma co_closed (n : ℕ) : (GM.homogeneousCochains.d 1 2).hom (co n) = 0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  apply ContinuousMap.ext
  intro z
  change ((GM.homogeneousCochains.d 1 2).hom (co n)).val x y z = 0
  rw [d12]
  change (coord n z - coord n y) - ((coord n z - coord n x) - (coord n y - coord n x)) = 0
  abel

lemma co_inj : Function.Injective co := by
  classical
  intro n m e
  by_contra hn
  let y : GG := fun i => Multiplicative.ofAdd (if i = n then 1 else 0)
  have h := congrArg (fun s : GM.homogeneousCochains.X 1 => s.val 1 y) e
  change (if n = n then 1 else 0 : F2) - 0 = (if m = n then 1 else 0) - 0 at h
  simp only [if_neg (Ne.symm hn), sub_zero] at h
  exact one_ne_zero h

lemma coh_inf : Infinite (continuousCohomology 1 GM) := by
  let K := GM.homogeneousCochains
  let f := K.liftCycles (TopModuleCat.kerι (K.d 1 2)) 2 ((ComplexShape.up ℕ).next_eq' rfl) (by simp)
  have hf : f ≫ K.iCycles 1 = TopModuleCat.kerι (K.d 1 2) := K.liftCycles_i ..
  have : IsIso (K.homologyπ 1) := K.isIso_homologyπ 0 1 ((ComplexShape.up ℕ).prev_eq' rfl) d01_zero
  let c (n : ℕ) : K.cycles 1 := f ⟨co n, co_closed n⟩
  apply Infinite.of_injective (fun n : ℕ => K.homologyπ 1 (c n))
  intro n m h
  have h' : c n = c m := tm_inj (K.homologyπ 1) h
  apply co_inj
  have hh := congrArg (K.iCycles 1) h'
  change (f ≫ K.iCycles 1) ⟨co n, co_closed n⟩ = (f ≫ K.iCycles 1) ⟨co m, co_closed m⟩ at hh
  rw [hf] at hh
  exact hh

lemma grp_finite_of_fg_tors {A : Type*} [AddCommGroup A]
    (hfg : AddGroup.FG A) (ht : IsAddTorsion A) : Finite A := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hfg
  exact Module.finite_of_fg_torsion A (isAddTorsion_iff_isTorsion_int.mp ht)

lemma grp_fg_of_finite {A : Type*} [AddCommGroup A] [Finite A] : AddGroup.FG A := by
  exact Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ A)

lemma fg_fail : ¬ HoldsInCohomology.{0} FinitelyGenerated FinitelyGenerated := by
  intro h
  have hc : Continuous (fun p : GG × GM => GM.ρ p.1 p.2) := continuous_snd
  have hm : FinitelyGenerated GM := grp_fg_of_finite (A := F2)
  have ht : IsAddTorsion (continuousCohomology 1 GM) := coh_tors GM isAddTorsion_of_finite 1
  have : Finite (continuousCohomology 1 GM) := grp_finite_of_fg_tors (h GG GM hc hm 1) ht
  have : Infinite (continuousCohomology 1 GM) := coh_inf
  exact not_finite (continuousCohomology 1 GM)

def fgLinear {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := map_add f
  map_smul' r x := map_zsmul f r x

lemma grp_fg_inj {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Injective f) (hB : AddGroup.FG B) : AddGroup.FG A := by
  have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr hB
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective (fgLinear f) hf)

lemma grp_fg_surj {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Surjective f) (hA : AddGroup.FG A) : AddGroup.FG B := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hA
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_surjective (fgLinear f) hf)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_293326.main := by
  have hs : HoldsInCohomology TorsionDivisible (IsSubgroupOf TorsionDivisible) := by
    intro G _ _ _ _ _ _ M _ _ hm n
    exact OMA.tors_embed _ (OMA.coh_tors M hm.1 n)
  refine ⟨OMA.neg_fail, hs, ?_, OMA.fg_fail, ?_, ?_⟩
  · intro G _ _ _ _ _ _ M _ ha hm n
    obtain ⟨B, iB, hB, f, hf⟩ := hs G M ha hm n
    let e := AddMonoidHom.ofInjective hf
    exact ⟨B, iB, hB, f.range, e.symm.toAddMonoidHom, e.symm.surjective⟩
  · intro h
    apply OMA.fg_fail
    intro G _ _ _ _ _ _ M _ ha hm n
    obtain ⟨B, iB, hB, f, hf⟩ := h G M ha hm n
    exact OMA.grp_fg_inj f hf hB
  · intro h
    apply OMA.fg_fail
    intro G _ _ _ _ _ _ M _ ha hm n
    obtain ⟨B, iB, hB, S, f, hf⟩ := h G M ha hm n
    exact OMA.grp_fg_surj f hf (OMA.grp_fg_inj S.subtype Subtype.val_injective hB)