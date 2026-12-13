import OMAStatements.S_mo_293326
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Algebra.Group.Pointwise

-- Credit: @nithinlw

namespace OMA_mo_293326_proof

open OMA.S_mo_293326 CategoryTheory Limits TopRep

universe u

/-! ### Helper 1: Explicit `LeftHomologyData` for `ShortComplex (TopModuleCat ℤ)` -/

private noncomputable abbrev topModuleLeftHomologyData (S : ShortComplex (TopModuleCat.{u} ℤ)) :
    S.LeftHomologyData :=
  ⟨TopModuleCat.ker S.g,
   TopModuleCat.coker ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)),
   TopModuleCat.kerι S.g,
   TopModuleCat.cokerπ _,
   TopModuleCat.kerι_comp S.g,
   TopModuleCat.isLimitKer S.g,
   by simp,
   TopModuleCat.isColimitCoker _⟩

/-! ### Helper 2: Every torsion abelian group embeds into a torsion divisible abelian group -/

private lemma injective_int_divisible (I : ModuleCat.{u} ℤ) [Injective I] :
    ∀ n : ℕ, n ≠ 0 → Function.Surjective (fun y : I => n • y) := by
  rcases I with @⟨V, hV1, hV2⟩
  obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  intro n hn x
  let φ : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ ModuleCat.of ℤ (ULift.{u} ℤ) :=
    ModuleCat.ofHom
      { toFun := fun z => ⟨(n : ℤ) * z.down⟩
        map_add' := fun a b => by ext; dsimp; ring
        map_smul' := fun r a => by ext; dsimp; ring }
  have hφ_mono : Mono φ := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have h1 : (n : ℤ) * a.down = (n : ℤ) * b.down := congrArg ULift.down hab
    have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact ULift.ext _ _ (mul_left_cancel₀ hnZ h1)
  let ψ : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ ModuleCat.of ℤ V :=
    ModuleCat.ofHom
      { toFun := fun z : ULift.{u} ℤ => z.down • x
        map_add' := fun a b => add_zsmul x a.down b.down
        map_smul' := fun r a => by dsimp; rw [mul_zsmul] }
  let g : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ ModuleCat.of ℤ V := Injective.factorThru ψ φ
  have hcomp : φ ≫ g = ψ := Injective.comp_factorThru ψ φ
  refine ⟨g ⟨1⟩, ?_⟩
  have h1 : g (φ ⟨1⟩) = ψ ⟨1⟩ := ConcreteCategory.congr_hom hcomp ⟨1⟩
  have hφ1 : φ ⟨1⟩ = (n : ℤ) • (⟨1⟩ : ULift.{u} ℤ) := by
    ext; change (n : ℤ) * 1 = (n : ℤ) * 1; rfl
  have h2 : g (φ ⟨1⟩) = (n : ℤ) • g ⟨1⟩ := by
    rw [hφ1]
    exact map_zsmul g.hom n ⟨1⟩
  have h3 : ψ ⟨1⟩ = x := one_zsmul x
  have h4 : (n : ℤ) • g ⟨1⟩ = x := h2.symm.trans (h1.trans h3)
  rwa [natCast_zsmul] at h4

private lemma torsion_embeds_in_torsionDivisible (A : Type u) [AddCommGroup A]
    (hA : IsAddTorsion A) :
    IsSubgroupOf TorsionDivisible A := by
  let M : ModuleCat.{u} ℤ := ModuleCat.of ℤ A
  let I : ModuleCat.{u} ℤ := Injective.under M
  let ι : M ⟶ I := Injective.ι M
  have hι_inj : Function.Injective ι := (ModuleCat.mono_iff_injective ι).mp inferInstance
  have hI_div := injective_int_divisible I
  let B : AddSubgroup I :=
    { carrier := {y : I | IsOfFinAddOrder y}
      zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩
      add_mem' := fun {x y} hx hy => hx.add hy
      neg_mem' := fun {x} hx => hx.neg }
  refine ⟨B, inferInstance, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro ⟨y, hy⟩
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hy with ⟨n, hn, hny⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    ext; exact hny
  · intro n hn ⟨b, hb⟩
    rcases hI_div n hn b with ⟨y, rfl⟩
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hb with ⟨k, hk, hkb⟩
    have hyB : y ∈ B := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k * n, Nat.mul_pos hk (Nat.pos_of_ne_zero hn), ?_⟩
      rw [mul_comm, mul_nsmul]
      exact hkb
    exact ⟨⟨y, hyB⟩, by ext; rfl⟩
  · exact
      { toFun := fun a => ⟨ι a, by
          rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a) with ⟨n, hn, hna⟩
          refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
          rw [← map_nsmul, hna, map_zero]⟩
        map_zero' := by ext; exact map_zero ι.hom
        map_add' := fun a b => by ext; exact map_add ι.hom a b }
  · intro a₁ a₂ heq
    exact hι_inj (congrArg Subtype.val heq)

private lemma isSubquotientOf_of_isSubgroupOf {P : GroupProperty.{u}} {A : Type u} [AddCommGroup A]
    (h : IsSubgroupOf P A) : IsSubquotientOf P A := by
  rcases h with ⟨B, hB, hPB, f, hfinj⟩
  let _ : AddCommGroup B := hB
  let e : A ≃ f.range := Equiv.ofInjective f hfinj
  let g : f.range →+ A :=
    { toFun := e.symm
      map_zero' := hfinj (by
        have h1 : f (e.symm 0) = (0 : f.range).1 := congrArg Subtype.val (e.apply_symm_apply 0)
        rw [h1, map_zero]; rfl)
      map_add' := fun x y => hfinj (by
        have hx : f (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
        have hy : f (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
        have hxy : f (e.symm (x + y)) = (x + y).1 := congrArg Subtype.val (e.apply_symm_apply (x + y))
        rw [map_add f, hx, hy, hxy]; rfl) }
  exact ⟨B, hB, hPB, f.range, g, e.symm.surjective⟩

/-! ### Helper 3: `C(G, Y)` is discrete and torsion when `G` is compact and `Y` is discrete & torsion -/

private lemma discreteTopology_continuousMap_of_compact_discrete
    {G Y : Type*} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Y] [DiscreteTopology Y] :
    DiscreteTopology C(G, Y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  have heq : ({f} : Set C(G, Y)) =
      ⋂ y ∈ Set.range f, {g : C(G, Y) | Set.MapsTo g (f ⁻¹' {y}) {y}} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.MapsTo,
      Set.mem_preimage]
    constructor
    · rintro rfl _ _ x hx; exact hx
    · intro h
      ext x
      exact h (f x) ⟨x, rfl⟩ rfl
  rw [heq]
  refine hfin.isOpen_biInter fun y _ => ?_
  have hK : IsCompact (f ⁻¹' {y}) :=
    (isClosed_discrete ({y} : Set Y)).preimage f.continuous |>.isCompact
  have hU : IsOpen ({y} : Set Y) := isOpen_discrete _
  exact ContinuousMap.isOpen_setOfPred_mapsTo hK hU

private lemma isAddTorsion_continuousMap_of_compact_discrete
    {G Y : Type*} [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
    (hY : IsAddTorsion Y) :
    IsAddTorsion C(G, Y) := by
  classical
  intro f
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  let s : Finset Y := hfin.toFinset
  have hord : ∀ y ∈ s, ∃ n : ℕ, 0 < n ∧ n • y = 0 :=
    fun y _ => isOfFinAddOrder_iff_nsmul_eq_zero.mp (hY y)
  choose ord hord_pos hord_zero using fun y : s => hord y.1 y.2
  let N : ℕ := ∏ y : s, ord y
  have hN_pos : 0 < N := Finset.prod_pos fun y _ => hord_pos y
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN_pos, ?_⟩
  ext x
  have hfx : f x ∈ s := hfin.mem_toFinset.mpr ⟨x, rfl⟩
  let yx : s := ⟨f x, hfx⟩
  have hdvd : ord yx ∣ N := Finset.dvd_prod_of_mem ord (Finset.mem_univ yx)
  rcases hdvd with ⟨k, hk⟩
  change N • f x = 0
  rw [hk, mul_nsmul, hord_zero yx, smul_zero]

private lemma resolutionX_discrete_and_torsion
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (M : TopRep.{u} ℤ G) [DiscreteTopology M] (hM : IsAddTorsion M) :
    ∀ n : ℕ, DiscreteTopology (resolutionX M n) ∧ IsAddTorsion (resolutionX M n)
  | 0 => ⟨inferInstance, hM⟩
  | n + 1 => by
    obtain ⟨hdisc, htors⟩ := resolutionX_discrete_and_torsion M hM n
    have _ : DiscreteTopology (resolutionX M n) := hdisc
    exact ⟨discreteTopology_continuousMap_of_compact_discrete,
      isAddTorsion_continuousMap_of_compact_discrete htors⟩

/-! ### Conjuncts 2 & 3: `TorsionDivisible` passes to subgroups and subquotients in cohomology -/

private lemma part2_subgroup :
    HoldsInCohomology.{u} TorsionDivisible (IsSubgroupOf TorsionDivisible) := by
  intro G _ _ _ _ _ _ M _ _ hM i
  apply torsion_embeds_in_torsionDivisible
  have htorsX : IsAddTorsion (resolutionX M (i + 1)) :=
    (resolutionX_discrete_and_torsion M hM.1 (i + 1)).2
  let S := (homogeneousCochains M).sc i
  let D := topModuleLeftHomologyData S
  let e : continuousCohomology i M ≅ D.H := D.homologyIso
  intro x
  have hsurj : Function.Surjective (D.π : D.K ⟶ D.H) := TopModuleCat.cokerπ_surjective _
  rcases hsurj (e.hom x) with ⟨k, hk⟩
  have hk_tors : IsOfFinAddOrder k.1.1 := htorsX k.1.1
  rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hk_tors with ⟨n, hn, hnk⟩
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  have h1 : n • k = 0 := by
    apply Subtype.ext; apply Subtype.ext; exact hnk
  have h2 : e.hom (n • x) = 0 := by
    change e.hom.hom (n • x) = 0
    rw [map_nsmul]
    change n • e.hom x = 0
    rw [← hk]
    change n • D.π.hom k = 0
    rw [← map_nsmul, h1, map_zero]
  have he_inj : Function.Injective e.hom := fun a b hab => by
    have := congrArg e.inv hab
    simpa [← ConcreteCategory.comp_apply] using this
  exact he_inj (h2.trans (map_zero e.hom.hom).symm)

private lemma part3_subquotient :
    HoldsInCohomology.{u} TorsionDivisible (IsSubquotientOf TorsionDivisible) := by
  intro G _ _ _ _ _ _ M _ hcont hM i
  exact isSubquotientOf_of_isSubgroupOf (part2_subgroup G M hcont hM i)

/-! ### Conjunct 1: `¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible` -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma part1_not_torsionDivisible :
    ¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible := by
  intro hHold
  let G := Multiplicative (ZMod 2)
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let Zsub : AddSubgroup ℚ := AddSubgroup.zmultiples (1 : ℚ)
  let QmodZ := ℚ ⧸ Zsub
  let _ : TopologicalSpace QmodZ := ⊥
  have _ : DiscreteTopology QmodZ := ⟨rfl⟩
  let signAct : G →* (QmodZ →L[ℤ] QmodZ) :=
    { toFun := fun g =>
        if g.toAdd = 0 then ContinuousLinearMap.id ℤ QmodZ
        else -ContinuousLinearMap.id ℤ QmodZ
      map_one' := by simp [G]; rfl
      map_mul' := fun g₁ g₂ => by
        ext x
        have h1 := zmod2_cases g₁.toAdd
        have h2 := zmod2_cases g₂.toAdd
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · have hm : (g₁ * g₂).toAdd = 0 := by rw [toAdd_mul, h1, h2]; decide
          simp [h1, h2, hm]
        · have hm : (g₁ * g₂).toAdd = 1 := by rw [toAdd_mul, h1, h2]; decide
          simp [h1, h2, hm]
        · have hm : (g₁ * g₂).toAdd = 1 := by rw [toAdd_mul, h1, h2]; decide
          simp [h1, h2, hm]
        · have hm : (g₁ * g₂).toAdd = 0 := by rw [toAdd_mul, h1, h2]; decide
          simp [h1, h2, hm] }
  let M : TopRep.{0} ℤ G := TopRep.of (ContRepresentation.ofMonoidHom signAct)
  have hcont : Continuous (fun p : G × M => M.ρ p.1 p.2) := continuous_of_discreteTopology
  have hM_td : TorsionDivisible M := by
    constructor
    · intro x
      refine QuotientAddGroup.induction_on x fun q => ?_
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.den, q.den_pos, ?_⟩
      change (q.den : ℕ) • QuotientAddGroup.mk' Zsub q = 0
      rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨q.num, ?_⟩
      dsimp only
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    · intro n hn x
      refine QuotientAddGroup.induction_on x fun q => ?_
      refine ⟨QuotientAddGroup.mk (q / (n : ℚ)), ?_⟩
      change n • QuotientAddGroup.mk' Zsub (q / (n : ℚ)) = QuotientAddGroup.mk' Zsub q
      rw [← map_nsmul, nsmul_eq_mul]
      have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [mul_div_cancel₀ q hnQ]
  have hH0 := hHold G M hcont hM_td 0
  let S := (homogeneousCochains M).sc' 0 0 1
  let D := topModuleLeftHomologyData S
  let e : continuousCohomology 0 M ≅ D.H :=
    ((homogeneousCochains M).homologyIsoSc' 0 0 1 (by simp) (by simp)).trans D.homologyIso
  have h2K : ∀ k : D.K, 2 • k = 0 := by
    intro k
    apply Subtype.ext; apply Subtype.ext
    ext g
    have hker : ((homogeneousCochains M).d 0 1).hom k.1 = 0 := k.2
    have hd0 : (d M 1).hom k.1.1 = 0 := by
      rw [← homogeneousCochains.d_apply M 0 k.1]
      exact congrArg Subtype.val hker
    have hconst : ∀ h : G, k.1.1 h = k.1.1 1 := fun h => by
      have h0 := ContinuousMap.congr_fun (ContinuousMap.congr_fun hd0 h) 1
      change k.1.1 1 - k.1.1 h = 0 at h0
      exact (sub_eq_zero.mp h0).symm
    let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
    have hinv := ContinuousMap.congr_fun (k.1.2 g₁) 1
    -- `((M.resolutionX 1).ρ g₁ k.1.1) 1 = M.ρ g₁ (k.1.1 (g₁⁻¹ * 1))`
    change M.ρ g₁ (k.1.1 (g₁⁻¹ * 1)) = k.1.1 1 at hinv
    have hneg : -(k.1.1 1) = k.1.1 1 := by
      rw [hconst (g₁⁻¹ * 1)] at hinv
      have hact : M.ρ g₁ (k.1.1 1) = -(k.1.1 1) := by
        change (if g₁.toAdd = 0 then ContinuousLinearMap.id ℤ QmodZ else -ContinuousLinearMap.id ℤ QmodZ) (k.1.1 1) = _
        have : g₁.toAdd ≠ 0 := by decide
        simp [this]
      rw [hact] at hinv
      exact hinv
    change 2 • k.1.1 g = 0
    rw [hconst g, two_nsmul]
    have : k.1.1 1 + k.1.1 1 = k.1.1 1 + (-(k.1.1 1)) := by rw [hneg]
    rw [this, add_neg_cancel]
  have h2H : ∀ y : continuousCohomology 0 M, 2 • y = 0 := by
    intro y
    rcases TopModuleCat.cokerπ_surjective _ (e.hom y) with ⟨k, hk⟩
    have he_inj : Function.Injective e.hom := fun a b hab => by
      have := congrArg e.inv hab
      simpa [← ConcreteCategory.comp_apply] using this
    apply he_inj
    change e.hom.hom (2 • y) = e.hom.hom 0
    rw [map_nsmul, map_zero]
    change 2 • e.hom y = 0
    rw [← hk]
    change 2 • D.π.hom k = 0
    rw [← map_nsmul, h2K k, map_zero]
  let x₀ : QmodZ := QuotientAddGroup.mk (1 / 2 : ℚ)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨m, hm⟩
    dsimp only at hm
    rw [zsmul_eq_mul, mul_one] at hm
    have h2m : (2 * m : ℚ) = 1 := by linarith
    have h2mZ : (2 * m : ℤ) = 1 := by exact_mod_cast h2m
    omega
  have hx₀_neg : -x₀ = x₀ := by
    change QuotientAddGroup.mk (-(1 / 2 : ℚ)) = QuotientAddGroup.mk (1 / 2 : ℚ)
    rw [QuotientAddGroup.eq]
    refine ⟨1, ?_⟩
    dsimp only
    rw [zsmul_eq_mul, mul_one]; norm_num
  let f₀ : C(G, M) := ContinuousMap.const G x₀
  have hf₀_inv : f₀ ∈ (resolutionX M 1).ρ.invariants := by
    intro g
    ext h
    change M.ρ g x₀ = x₀
    have hg := zmod2_cases g.toAdd
    rcases hg with hg | hg
    · change (if g.toAdd = 0 then ContinuousLinearMap.id ℤ QmodZ else -ContinuousLinearMap.id ℤ QmodZ) x₀ = x₀
      simp [hg]
    · change (if g.toAdd = 0 then ContinuousLinearMap.id ℤ QmodZ else -ContinuousLinearMap.id ℤ QmodZ) x₀ = x₀
      simp [hg, hx₀_neg]
  have hf₀_ker : (⟨f₀, hf₀_inv⟩ : S.X₂) ∈ (S.g).hom.ker := by
    change ((homogeneousCochains M).d 0 1).hom ⟨f₀, hf₀_inv⟩ = 0
    apply Subtype.ext
    ext g h
    change x₀ - x₀ = 0
    exact sub_self x₀
  let k₀ : D.K := ⟨⟨f₀, hf₀_inv⟩, hf₀_ker⟩
  have hk₀_ne : D.π k₀ ≠ 0 := by
    intro hzero
    change Submodule.mkQ _ k₀ = 0 at hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    rcases hzero with ⟨u, hu⟩
    have hSf0 : S.f = 0 := (homogeneousCochains M).shape 0 0 (by simp)
    have hDf0 : (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero) = 0 := by
      apply (cancel_mono (TopModuleCat.kerι S.g)).mp
      change D.f' ≫ D.i = 0 ≫ D.i
      rw [D.f'_i, hSf0, zero_comp]
    rw [hDf0] at hu
    have hk0 : k₀ = 0 := by simpa using hu.symm
    have hval : f₀ 1 = 0 := congrArg (fun z : D.K => z.1.1 1) hk0
    exact hx₀_ne hval
  obtain ⟨y, hy⟩ := hH0.2 2 (by norm_num) (e.inv (D.π k₀))
  have h0 : e.inv (D.π k₀) = 0 := by
    dsimp only at hy
    rw [← hy, h2H y]
  have h1 : D.π k₀ = 0 := by
    have h := congrArg e.hom h0
    have hcancel : e.hom (e.inv (D.π k₀)) = D.π k₀ := ConcreteCategory.congr_hom e.inv_hom_id (D.π k₀)
    rw [hcancel] at h
    exact h.trans (map_zero e.hom.hom)
  exact hk₀_ne h1

/-! ### Conjuncts 4, 5, 6: `FinitelyGenerated` fails even for subquotients -/

private lemma addSubgroup_closure_eq_span_int {A : Type*} [AddCommGroup A] (S : Set A) :
    AddSubgroup.closure S = (Submodule.span ℤ S).toAddSubgroup := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    exact fun x hx => Submodule.subset_span hx
  · intro x hx
    change x ∈ Submodule.span ℤ S at hx
    refine Submodule.span_induction (fun y hy => AddSubgroup.subset_closure hy)
      (AddSubgroup.zero_mem _) (fun _ _ _ _ ha hb => AddSubgroup.add_mem _ ha hb)
      (fun r _ _ ha => AddSubgroup.zsmul_mem _ ha r) hx

private lemma fg_of_subquotient_fg {A : Type} [AddCommGroup A]
    (h : IsSubquotientOf FinitelyGenerated A) : FinitelyGenerated A := by
  rcases h with ⟨B, hB, hBfg, S, f, hf⟩
  let _ : AddCommGroup B := hB
  have hBmod : Module.Finite ℤ B := by
    rw [Module.finite_def]
    rcases hBfg with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x ∈ AddSubgroup.closure (T : Set B) := hT.symm ▸ AddSubgroup.mem_top x
    rwa [addSubgroup_closure_eq_span_int] at hx
  have _ : Module.Finite ℤ B := hBmod
  have hSmod : Module.Finite ℤ S := by
    let S' : Submodule ℤ B := S.toIntSubmodule
    have hfg' : S'.FG := IsNoetherian.noetherian S'
    exact Module.Finite.iff_fg.mpr hfg'
  have _ : Module.Finite ℤ S := hSmod
  have hAmod : Module.Finite ℤ A :=
    Module.Finite.of_surjective f.toIntLinearMap hf
  rcases Module.finite_def.mp hAmod with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  ext x
  simp only [AddSubgroup.mem_top, iff_true]
  rw [addSubgroup_closure_eq_span_int]
  change x ∈ Submodule.span ℤ (T : Set A)
  rw [hT]; exact Submodule.mem_top

private lemma finite_of_fg_two_torsion {A : Type*} [AddCommGroup A]
    (hfg : AddGroup.FG A) (h2 : ∀ x : A, 2 • x = 0) : Finite A := by
  classical
  rcases hfg with ⟨T, hT⟩
  let φ : Finset T → A := fun U => ∑ u ∈ U, u.1
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ AddSubgroup.closure (T : Set A) := hT.symm ▸ AddSubgroup.mem_top x
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro a ha
      exact ⟨{⟨a, ha⟩}, by simp [φ]⟩
    · exact ⟨∅, by simp [φ]⟩
    · rintro a b _ _ ⟨Ua, rfl⟩ ⟨Ub, rfl⟩
      refine ⟨symmDiff Ua Ub, ?_⟩
      unfold φ
      have hs1 : (∑ u ∈ Ua \ (Ua ∩ Ub), u.1) + (∑ u ∈ Ua ∩ Ub, u.1) = ∑ u ∈ Ua, u.1 :=
        Finset.sum_sdiff Finset.inter_subset_left
      have hs2 : (∑ u ∈ Ub \ (Ua ∩ Ub), u.1) + (∑ u ∈ Ua ∩ Ub, u.1) = ∑ u ∈ Ub, u.1 :=
        Finset.sum_sdiff Finset.inter_subset_right
      have heq1 : Ua \ (Ua ∩ Ub) = Ua \ Ub := by ext u; simp
      have heq2 : Ub \ (Ua ∩ Ub) = Ub \ Ua := by ext u; simp
      rw [heq1] at hs1; rw [heq2] at hs2
      have h1 : (∑ u ∈ Ua, u.1) + ∑ u ∈ Ub, u.1 =
          (∑ u ∈ Ua \ Ub, u.1) + (∑ u ∈ Ub \ Ua, u.1) + 2 • ∑ u ∈ Ua ∩ Ub, u.1 := by
        rw [← hs1, ← hs2, two_nsmul]; abel
      have h2sum : 2 • ∑ u ∈ Ua ∩ Ub, u.1 = 0 := h2 _
      rw [h2sum, add_zero] at h1
      rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, h1]
    · rintro a _ ⟨Ua, rfl⟩
      refine ⟨Ua, ?_⟩
      have h0 : 2 • φ Ua = 0 := h2 (φ Ua)
      rw [two_nsmul] at h0
      exact eq_neg_of_add_eq_zero_left h0
  exact Finite.of_surjective φ hsurj

private lemma part6_not_subquotient_fg :
    ¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubquotientOf FinitelyGenerated) := by
  intro hHold
  let G := ℕ → Multiplicative (ZMod 2)
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let trivAct : G →* (ZMod 2 →L[ℤ] ZMod 2) := 1
  let M : TopRep.{0} ℤ G := TopRep.of (ContRepresentation.ofMonoidHom trivAct)
  have hcont : Continuous (fun p : G × M => M.ρ p.1 p.2) := continuous_snd
  have hM_fg : FinitelyGenerated M := ⟨Finset.univ, by ext x; simp⟩
  have hH1_fg : FinitelyGenerated (continuousCohomology 1 M) :=
    fg_of_subquotient_fg (hHold G M hcont hM_fg 1)
  let S := (homogeneousCochains M).sc' 0 1 2
  let D := topModuleLeftHomologyData S
  let e : continuousCohomology 1 M ≅ D.H :=
    ((homogeneousCochains M).homologyIsoSc' 0 1 2 (by simp) (by simp)).trans D.homologyIso
  have h2H : ∀ y : continuousCohomology 1 M, 2 • y = 0 := by
    intro y
    rcases TopModuleCat.cokerπ_surjective _ (e.hom y) with ⟨k, hk⟩
    have h2k : 2 • k = 0 := by
      apply Subtype.ext; apply Subtype.ext; ext g h
      change 2 • k.1.1 g h = 0
      rw [two_nsmul]
      exact (by decide : ∀ z : ZMod 2, z + z = 0) _
    have he_inj : Function.Injective e.hom := fun a b hab => by
      have := congrArg e.inv hab
      simpa [← ConcreteCategory.comp_apply] using this
    apply he_inj
    change e.hom.hom (2 • y) = e.hom.hom 0
    rw [map_nsmul, map_zero]
    change 2 • e.hom y = 0
    rw [← hk]
    change 2 • D.π.hom k = 0
    rw [← map_nsmul, h2k, map_zero]
  have hFin : Finite (continuousCohomology 1 M) := finite_of_fg_two_torsion hH1_fg h2H
  have hd01 : S.f = 0 := by
    change (homogeneousCochains M).d 0 1 = 0
    ext b
    apply Subtype.ext
    ext g h
    have hb_const : ∀ x : G, b.1 x = b.1 1 := fun x => by
      have hinv := ContinuousMap.congr_fun (b.2 x⁻¹) 1
      change b.1 (x⁻¹⁻¹ * 1) = b.1 1 at hinv
      rw [mul_one, inv_inv] at hinv
      exact hinv
    change b.1 h - b.1 g = 0
    rw [hb_const h, hb_const g, sub_self]
  have hπ_inj : Function.Injective D.π := by
    intro k₁ k₂ heq
    have hsub : D.π (k₁ - k₂) = 0 := by
      change D.π.hom (k₁ - k₂) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr heq
    change Submodule.mkQ _ (k₁ - k₂) = 0 at hsub
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
    rcases hsub with ⟨u, hu⟩
    have hzero : (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero) = 0 := by
      apply (cancel_mono (TopModuleCat.kerι S.g)).mp
      change D.f' ≫ D.i = 0 ≫ D.i
      rw [D.f'_i, hd01, zero_comp]
    rw [hzero] at hu
    have : k₁ - k₂ = 0 := by simpa using hu.symm
    exact sub_eq_zero.mp this
  let c : ℕ → C(G, C(G, M)) := fun n =>
    { toFun := fun g =>
        { toFun := fun h => (g n).toAdd - (h n).toAdd
          continuous_toFun := by
            have _ : DiscreteTopology M := ⟨rfl⟩
            exact (continuous_of_discreteTopology (f := fun a : Multiplicative (ZMod 2) => (g n).toAdd - a.toAdd)).comp
              (continuous_apply n) }
      continuous_toFun := by
        have _ : DiscreteTopology M := ⟨rfl⟩
        have _ : DiscreteTopology C(G, M) := discreteTopology_continuousMap_of_compact_discrete
        exact (continuous_of_discreteTopology (f := fun a : Multiplicative (ZMod 2) =>
          (⟨fun h => a.toAdd - (h n).toAdd,
            (continuous_of_discreteTopology (f := fun b : Multiplicative (ZMod 2) => a.toAdd - b.toAdd)).comp
              (continuous_apply n)⟩ : C(G, M)))).comp (continuous_apply n) }
  have hc_inv : ∀ n : ℕ, c n ∈ (resolutionX M 2).ρ.invariants := fun n g => by
    ext x y
    change (g⁻¹ n * x n).toAdd - (g⁻¹ n * y n).toAdd = (x n).toAdd - (y n).toAdd
    rw [toAdd_mul, toAdd_mul]
    abel
  have hc_ker : ∀ n : ℕ, (⟨c n, hc_inv n⟩ : S.X₂) ∈ S.g.hom.ker := fun n => by
    change ((homogeneousCochains M).d 1 2).hom ⟨c n, hc_inv n⟩ = 0
    apply Subtype.ext
    ext g₀ g₁ g₂
    change ((g₁ n).toAdd - (g₂ n).toAdd) - (((g₀ n).toAdd - (g₂ n).toAdd) - ((g₀ n).toAdd - (g₁ n).toAdd)) = 0
    abel
  let φ : ℕ → continuousCohomology 1 M := fun n => e.inv (D.π ⟨⟨c n, hc_inv n⟩, hc_ker n⟩)
  have hφ_inj : Function.Injective φ := by
    intro n m heq
    have h1 : D.π ⟨⟨c n, hc_inv n⟩, hc_ker n⟩ = D.π ⟨⟨c m, hc_inv m⟩, hc_ker m⟩ := by
      have h := congrArg e.hom heq
      dsimp only [φ] at h
      have hcancel : ∀ z : D.H, e.hom (e.inv z) = z := fun z => by
        have := ConcreteCategory.congr_hom e.inv_hom_id z
        exact this
      rw [hcancel, hcancel] at h
      exact h
    have h2 := hπ_inj h1
    have hval := congrArg (fun z : D.K => z.1.1 (Function.update 1 n (Multiplicative.ofAdd (1 : ZMod 2))) 1) h2
    by_contra hne
    have h1n : (1 : G) n = 1 := rfl
    have h1m : (1 : G) m = 1 := rfl
    have hL : (c n) (Function.update 1 n (Multiplicative.ofAdd (1 : ZMod 2))) 1 = (1 : ZMod 2) := by
      change (Function.update (1 : G) n (Multiplicative.ofAdd (1 : ZMod 2)) n).toAdd - ((1 : G) n).toAdd = 1
      rw [Function.update_self, h1n]; decide
    have hR : (c m) (Function.update 1 n (Multiplicative.ofAdd (1 : ZMod 2))) 1 = (0 : ZMod 2) := by
      change (Function.update (1 : G) n (Multiplicative.ofAdd (1 : ZMod 2)) m).toAdd - ((1 : G) m).toAdd = 0
      rw [Function.update_of_ne (Ne.symm hne), h1m]; decide
    have : (1 : ZMod 2) = 0 := hL.symm.trans (hval.trans hR)
    exact one_ne_zero this
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_injective φ hφ_inj)

private lemma part5_not_subgroup_fg :
    ¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubgroupOf FinitelyGenerated) := by
  intro h
  apply part6_not_subquotient_fg
  intro G _ _ _ _ _ _ M _ hcont hM i
  exact isSubquotientOf_of_isSubgroupOf (h G M hcont hM i)

private lemma part4_not_fg :
    ¬ HoldsInCohomology.{0} FinitelyGenerated FinitelyGenerated := by
  intro h
  apply part5_not_subgroup_fg
  intro G _ _ _ _ _ _ M _ hcont hM i
  exact ⟨continuousCohomology i M, inferInstance, h G M hcont hM i, AddMonoidHom.id _, Function.injective_id⟩

private lemma main_proof :
    (¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible) ∧
    HoldsInCohomology.{u} TorsionDivisible (IsSubgroupOf TorsionDivisible) ∧
    HoldsInCohomology.{u} TorsionDivisible (IsSubquotientOf TorsionDivisible) ∧
    (¬ HoldsInCohomology.{0} FinitelyGenerated FinitelyGenerated) ∧
    (¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubgroupOf FinitelyGenerated)) ∧
    (¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubquotientOf FinitelyGenerated)) :=
  ⟨part1_not_torsionDivisible, part2_subgroup, part3_subquotient,
   part4_not_fg, part5_not_subgroup_fg, part6_not_subquotient_fg⟩

end OMA_mo_293326_proof

theorem OMA.solution : type_of% @OMA.S_mo_293326.main :=
  @OMA_mo_293326_proof.main_proof
