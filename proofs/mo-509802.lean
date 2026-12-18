import OMAStatements.S_mo_509802

/-!
# Proof of OMA.S_mo_509802.main

Implements the full resolution of all three questions of MO 509802:
1. Any left Kan extension `RT` of `T R` along `Q.op` vanishes identically because for every
   two-term complex `A = (A₁ → A₀)` we can pass to `A' = (A₁ →[0] H₀(A))` via two maps
   `πA, zA : A ⟶ A'` that become equal in `D`, while `(T R).map πA.op` is surjective and
   `(T R).map zA.op = 0`.
2. For `R = ℤ` and `M = ℤ / 2ℤ`, every projective presentation `P` of `M` has Auslander
   transpose stably isomorphic to `ℤ / 2ℤ`, which does not factor through any projective
   `ℤ`-module; hence `RT` is neither the Auslander transpose nor an absolute left Kan extension.
3. Passing to `StableModCat R`, for every ring `R` and localization `Q`, `H₀ : D ⥤ FPMod R`
   is an equivalence of categories, and lifting a projective-presentation functor along `H₀.op`
   yields a pointwise left Kan extension `RTs` computing the Auslander transpose in
   `StableModCat R` at every `0 → M`.
-/

open CategoryTheory Opposite

namespace OMA.Proof_mo_509802

open OMA.S_mo_509802

section Helpers

/-- Quotienting `X₀` by `range d` preserves finite presentation when `X₁` and `X₀` are
finitely presentable. -/
theorem h0_finitePresentation {R : Type} [Ring R] (A : TwoTermComplex R) :
    Module.FinitePresentation Rᵐᵒᵖ (h0Obj A) := by
  classical
  obtain ⟨s0, hs0, hker0⟩ := Module.FinitePresentation.out (R := Rᵐᵒᵖ) (M := A.X0.toModuleCat)
  obtain ⟨s1, hs1, _⟩ := Module.FinitePresentation.out (R := Rᵐᵒᵖ) (M := A.X1.toModuleCat)
  let q : A.X0.toModuleCat →ₗ[Rᵐᵒᵖ] h0Obj A := Submodule.mkQ (LinearMap.range A.d.hom)
  let s : Finset (h0Obj A) := s0.image q
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.coe_image, ← Submodule.map_span, hs0, Submodule.map_top, LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective _
  · let L0 := Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s0 → A.X0.toModuleCat)
    let Ls := Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s → h0Obj A)
    have hL0_surj : Function.Surjective L0 := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
      exact hs0
    let projIdx : s0 → s := fun x => ⟨q x.1, Finset.mem_image_of_mem q x.2⟩
    let projMap : (s0 →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (s →₀ Rᵐᵒᵖ) :=
      Finsupp.lmapDomain Rᵐᵒᵖ Rᵐᵒᵖ projIdx
    have hcomm : Ls.comp projMap = q.comp L0 := by
      apply Finsupp.lhom_ext'
      intro x
      apply LinearMap.ext_ring
      simp [Ls, L0, projMap, projIdx]
    let secIdx : s → s0 := fun y =>
      ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
    have hsec_eq (y : s) : q (secIdx y).1 = y.1 :=
      (Finset.mem_image.mp y.2).choose_spec.2
    let secMap : (s →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (s0 →₀ Rᵐᵒᵖ) :=
      Finsupp.lmapDomain Rᵐᵒᵖ Rᵐᵒᵖ secIdx
    have hproj_sec (a : s →₀ Rᵐᵒᵖ) : projMap (secMap a) = a := by
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single y r =>
        change Finsupp.mapDomain projIdx (Finsupp.mapDomain secIdx (Finsupp.single y r)) =
          Finsupp.single y r
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        have hidx : projIdx (secIdx y) = y := Subtype.ext (hsec_eq y)
        rw [hidx]
    let w : s1 → (s0 →₀ Rᵐᵒᵖ) := fun x => (hL0_surj (A.d.hom x.1)).choose
    have hw (x : s1) : L0 (w x) = A.d.hom x.1 :=
      (hL0_surj (A.d.hom x.1)).choose_spec
    let K : Submodule Rᵐᵒᵖ (s0 →₀ Rᵐᵒᵖ) :=
      LinearMap.ker L0 ⊔ Submodule.span Rᵐᵒᵖ (Set.range w)
    have hK_fg : K.FG := hker0.sup (Submodule.fg_span (Set.finite_range w))
    have hker_eq : LinearMap.ker Ls = K.map projMap := by
      apply le_antisymm
      · intro a ha
        have ha0 : Ls a = 0 := ha
        let b := secMap a
        have hqb : q (L0 b) = 0 := by
          have := LinearMap.congr_fun hcomm b
          simpa [b, hproj_sec a, ha0] using this.symm
        have hmem_range : L0 b ∈ LinearMap.range A.d.hom :=
          (Submodule.Quotient.mk_eq_zero _).mp hqb
        rcases hmem_range with ⟨u, hu⟩
        have hu_span : u ∈ Submodule.span Rᵐᵒᵖ (s1 : Set A.X1.toModuleCat) := by
          rw [hs1]; trivial
        have hL1_surj : Function.Surjective
            (Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s1 → A.X1.toModuleCat)) := by
          rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
          exact hs1
        obtain ⟨c, hc⟩ := hL1_surj u
        let cw : s0 →₀ Rᵐᵒᵖ := Finsupp.linearCombination Rᵐᵒᵖ w c
        have hcw_mem : cw ∈ Submodule.span Rᵐᵒᵖ (Set.range w) := by
          dsimp only [cw]
          rw [Finsupp.linearCombination_apply]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hL0_cw : L0 cw = L0 b := by
          rw [← hu, ← hc]
          simp only [cw, Finsupp.linearCombination_apply, map_finsuppSum, map_smul, hw]
        have hdiff : b - cw ∈ LinearMap.ker L0 := by
          simp [LinearMap.mem_ker, hL0_cw]
        have hbK : b ∈ K := by
          rw [show b = (b - cw) + cw by abel]
          exact Submodule.add_mem_sup hdiff hcw_mem
        exact ⟨b, hbK, hproj_sec a⟩
      · rintro a ⟨b, hb, rfl⟩
        rcases Submodule.mem_sup.mp hb with ⟨k, hk, c, hc, rfl⟩
        simp only [LinearMap.mem_ker, map_add]
        have hk0 : Ls (projMap k) = 0 := by
          have := LinearMap.congr_fun hcomm k
          simpa [LinearMap.mem_ker.mp hk] using this
        have hc0 : Ls (projMap c) = 0 := by
          have hsub : Submodule.span Rᵐᵒᵖ (Set.range w) ≤ LinearMap.ker (Ls.comp projMap) := by
            rw [Submodule.span_le]
            rintro _ ⟨x, rfl⟩
            simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
            change (Ls.comp projMap) (w x) = 0
            rw [hcomm, LinearMap.comp_apply, hw]
            exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x.1, rfl⟩
          exact hsub hc
        simp [hk0, hc0]
    rw [hker_eq]
    exact hK_fg.map projMap

/-- `H₀` of a two-term complex packaged as a finitely presentable right `R`-module. -/
def h0FP {R : Type} [Ring R] (A : TwoTermComplex R) : FPMod R where
  toModuleCat := ModuleCat.of Rᵐᵒᵖ (h0Obj A)
  fp := h0_finitePresentation A

/-- The canonical two-term complex `A' = (A₁ →[0] H₀(A))` associated to `A`. -/
def zeroDiffComplex {R : Type} [Ring R] (A : TwoTermComplex R) : TwoTermComplex R where
  X1 := A.X1
  X0 := h0FP A
  d := ModuleCat.ofHom 0

private theorem twoTerm_ext {R : Type} [Ring R] {A B : TwoTermComplex R} {f g : A ⟶ B}
    (h1 : f.f1 = g.f1) (h0 : f.f0 = g.f0) : f = g := by
  rcases f with ⟨f1, f0, hf⟩
  rcases g with ⟨g1, g0, hg⟩
  dsimp at h1 h0
  subst h1
  subst h0
  rfl

/-- The canonical map `πA : A ⟶ zeroDiffComplex A` with `f1 = id` and `f0 = mkQ`. -/
def piToZeroDiff {R : Type} [Ring R] (A : TwoTermComplex R) : A ⟶ zeroDiffComplex A where
  f1 := 𝟙 A.X1
  f0 := ModuleCat.ofHom (Submodule.mkQ (LinearMap.range A.d.hom))
  comm := by
    apply ModuleCat.hom_ext
    ext x
    change (0 : h0Obj A) = Submodule.mkQ (LinearMap.range A.d.hom) (A.d.hom x)
    symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- The zero-at-degree-1 map `zA : A ⟶ zeroDiffComplex A` with `f1 = 0` and `f0 = mkQ`. -/
def zero1ToZeroDiff {R : Type} [Ring R] (A : TwoTermComplex R) : A ⟶ zeroDiffComplex A where
  f1 := ModuleCat.ofHom 0
  f0 := ModuleCat.ofHom (Submodule.mkQ (LinearMap.range A.d.hom))
  comm := by
    apply ModuleCat.hom_ext
    ext x
    change (0 : h0Obj A) = Submodule.mkQ (LinearMap.range A.d.hom) (A.d.hom x)
    symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- The projection `ρA : zeroDiffComplex A ⟶ zeroToMod (h0FP A)`. -/
def zeroDiffToZeroToMod {R : Type} [Ring R] (A : TwoTermComplex R) :
    zeroDiffComplex A ⟶ zeroToMod (h0FP A) where
  f1 := ModuleCat.ofHom 0
  f0 := 𝟙 (h0FP A)
  comm := by
    apply ModuleCat.hom_ext
    ext x
    rfl

private theorem h0Map_piToZeroDiff {R : Type} [Ring R] (A : TwoTermComplex R) :
    h0IsoMorphisms R (piToZeroDiff A) := by
  change Function.Bijective (h0Map (piToZeroDiff A))
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h' : Submodule.Quotient.mk (p := LinearMap.range (zeroDiffComplex A).d.hom)
        (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (Submodule.Quotient.mk y) := hxy
    have hsub : Submodule.Quotient.mk x - Submodule.Quotient.mk y ∈
        LinearMap.range (zeroDiffComplex A).d.hom :=
      (Submodule.Quotient.eq _).mp h'
    have h0 : (zeroDiffComplex A).d.hom = 0 := rfl
    rw [h0, LinearMap.range_zero, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  · intro y
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y'
    exact ⟨Submodule.Quotient.mk x, rfl⟩

private theorem h0Map_zero1ToZeroDiff {R : Type} [Ring R] (A : TwoTermComplex R) :
    h0IsoMorphisms R (zero1ToZeroDiff A) := by
  change Function.Bijective (h0Map (zero1ToZeroDiff A))
  have heq : h0Map (zero1ToZeroDiff A) = h0Map (piToZeroDiff A) := by
    ext x
    rfl
  rw [heq]
  exact h0Map_piToZeroDiff A

private theorem h0Map_zeroDiffToZeroToMod {R : Type} [Ring R] (A : TwoTermComplex R) :
    h0IsoMorphisms R (zeroDiffToZeroToMod A) := by
  change Function.Bijective (h0Map (zeroDiffToZeroToMod A))
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h' : Submodule.Quotient.mk (p := LinearMap.range (zeroToMod (h0FP A)).d.hom) x =
        Submodule.Quotient.mk y := hxy
    have hsub := (Submodule.Quotient.eq _).mp h'
    have h0 : (zeroToMod (h0FP A)).d.hom = 0 := rfl
    rw [h0, LinearMap.range_zero, Submodule.mem_bot] at hsub
    have hxy0 : x = y := sub_eq_zero.mp hsub
    rw [hxy0]
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem Q_pi_eq_Q_zero1 {R : Type} [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (A : TwoTermComplex R) :
    Q.map (piToZeroDiff A) = Q.map (zero1ToZeroDiff A) := by
  have hcomp : piToZeroDiff A ≫ zeroDiffToZeroToMod A =
      zero1ToZeroDiff A ≫ zeroDiffToZeroToMod A := by
    apply twoTerm_ext
    · apply ModuleCat.hom_ext; ext x; rfl
    · apply ModuleCat.hom_ext; ext x; rfl
  have hQ := congrArg Q.map hcomp
  rw [Q.map_comp, Q.map_comp] at hQ
  have : IsIso (Q.map (zeroDiffToZeroToMod A)) :=
    Localization.inverts Q (h0IsoMorphisms R) (zeroDiffToZeroToMod A) (h0Map_zeroDiffToZeroToMod A)
  exact (cancel_mono (Q.map (zeroDiffToZeroToMod A))).mp hQ

theorem T_pi_surjective {R : Type} [Ring R] (A : TwoTermComplex R) :
    Function.Surjective ((T R).map (piToZeroDiff A).op).hom := by
  intro y
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨Submodule.Quotient.mk φ, ?_⟩
  rfl

theorem T_zero1_eq_zero {R : Type} [Ring R] (A : TwoTermComplex R) :
    (T R).map (zero1ToZeroDiff A).op = 0 := by
  apply ModuleCat.hom_ext
  ext y
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk (dualMap (zero1ToZeroDiff A).f1 φ) = 0
  have hd : dualMap (zero1ToZeroDiff A).f1 φ = 0 := by
    ext x
    change φ ((0 : A.X1.toModuleCat →ₗ[Rᵐᵒᵖ] (zeroDiffComplex A).X1.toModuleCat) x) = 0
    simp
  rw [hd]
  rfl

/-- Any natural transformation `β : T R ⟶ Q.op ⋙ G` vanishes identically. -/
theorem natTrans_eq_zero {R : Type} [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (G : Dᵒᵖ ⥤ ModuleCat.{0} R) (β : T R ⟶ Q.op ⋙ G)
    (A : TwoTermComplex R) : β.app (op A) = 0 := by
  have hnat1 := β.naturality (piToZeroDiff A).op
  have hnat2 := β.naturality (zero1ToZeroDiff A).op
  have hQ : Q.op.map (piToZeroDiff A).op = Q.op.map (zero1ToZeroDiff A).op := by
    exact congrArg Quiver.Hom.op (Q_pi_eq_Q_zero1 D Q A)
  have hcomp : (T R).map (piToZeroDiff A).op ≫ β.app (op A) =
      (T R).map (zero1ToZeroDiff A).op ≫ β.app (op A) := by
    calc (T R).map (piToZeroDiff A).op ≫ β.app (op A)
        = β.app (op (zeroDiffComplex A)) ≫ G.map (Q.op.map (piToZeroDiff A).op) := hnat1
      _ = β.app (op (zeroDiffComplex A)) ≫ G.map (Q.op.map (zero1ToZeroDiff A).op) := by rw [hQ]
      _ = (T R).map (zero1ToZeroDiff A).op ≫ β.app (op A) := hnat2.symm
  rw [T_zero1_eq_zero, Limits.zero_comp] at hcomp
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨y, hy⟩ := T_pi_surjective A x
  have h := congrArg (fun f : (T R).obj (op (zeroDiffComplex A)) ⟶ G.obj (op (Q.obj A)) =>
    f.hom y) hcomp
  have hlhs : (β.app (op A)).hom x =
      ((T R).map (piToZeroDiff A).op ≫ β.app (op A)).hom y := by
    rw [← hy]
    rfl
  exact hlhs.trans h

end Helpers

section Part1

/-- Part 1: the zero functor is a pointwise left Kan extension of `T R` along `Q.op`,
and every left Kan extension of `T R` along `Q.op` is identically zero. -/
theorem part1 (R : Type) [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    (∃ (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
      Nonempty ((Functor.LeftExtension.mk RT α).IsPointwiseLeftKanExtension) ∧
      RT.IsLeftKanExtension α) ∧
    ∀ (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
      RT.IsLeftKanExtension α → ∀ d : Dᵒᵖ, Subsingleton (RT.obj d) := by
  refine ⟨?_, ?_⟩
  · let RT : Dᵒᵖ ⥤ ModuleCat.{0} R := (Functor.const Dᵒᵖ).obj (ModuleCat.of R PUnit)
    let α : T R ⟶ Q.op ⋙ RT := 0
    let E : Q.op.LeftExtension (T R) := Functor.LeftExtension.mk RT α
    have hpw : E.IsPointwiseLeftKanExtension := fun d => by
      refine Limits.IsColimit.mk (fun s => 0) ?_ ?_
      · intro s j
        have hzero : s.ι.app j = 0 := by
          let A := j.left.unop
          let h' : Q.op.obj (op (zeroDiffComplex A)) ⟶ d :=
            (Q.map (piToZeroDiff A)).op ≫ j.hom
          let j' : CostructuredArrow Q.op d := CostructuredArrow.mk h'
          let u1 : j' ⟶ j := CostructuredArrow.homMk (piToZeroDiff A).op rfl
          let u2 : j' ⟶ j := CostructuredArrow.homMk (zero1ToZeroDiff A).op (by
            dsimp [j', h']
            have hQ := Q_pi_eq_Q_zero1 D Q A
            change (Q.map (zero1ToZeroDiff A)).op ≫ j.hom = (Q.map (piToZeroDiff A)).op ≫ j.hom
            rw [hQ])
          have hw1 := s.w u1
          have hw2 := s.w u2
          have hT : (T R).map (piToZeroDiff A).op ≫ s.ι.app j = 0 := by
            refine (hw1.trans hw2.symm).trans ?_
            have hz : ((CostructuredArrow.proj Q.op d ⋙ T R).map u2) = 0 := T_zero1_eq_zero A
            rw [hz, Limits.zero_comp]
            rfl
          apply ModuleCat.hom_ext
          ext x
          obtain ⟨y, hy⟩ := T_pi_surjective A x
          have h := congrArg (fun f => f.hom y) hT
          have hlhs : (s.ι.app j).hom x = ((T R).map (piToZeroDiff A).op ≫ s.ι.app j).hom y := by
            rw [← hy]
            rfl
          exact hlhs.trans h
        rw [hzero, Limits.comp_zero]
      · intro s m _
        apply ModuleCat.hom_ext
        ext x
        rcases x with ⟨⟩
        change m.hom (0 : PUnit) = 0
        exact map_zero m.hom
    exact ⟨RT, α, ⟨hpw⟩, hpw.isLeftKanExtension⟩
  · intro RT α hRT d
    have hα : α = 0 := by
      apply NatTrans.ext
      funext A
      exact natTrans_eq_zero D Q RT α A.unop
    have hid : 𝟙 RT = (0 : RT ⟶ RT) := by
      apply Functor.hom_ext_of_isLeftKanExtension RT α (G := RT)
      rw [hα]
      simp
    have hd : 𝟙 (RT.obj d) = 0 := congrArg (fun η : RT ⟶ RT => η.app d) hid
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := by
      have := congrArg (fun f : RT.obj d ⟶ RT.obj d => f.hom x) hd
      simpa using this
    have hy : y = 0 := by
      have := congrArg (fun f : RT.obj d ⟶ RT.obj d => f.hom y) hd
      simpa using this
    exact hx.trans hy.symm

end Part1

section EquivalenceAndPart3

/-- `H₀` as a functor `TwoTermComplex R ⥤ FPMod R`. -/
def h0Functor (R : Type) [Ring R] : TwoTermComplex R ⥤ FPMod R where
  obj := h0FP
  map f := ModuleCat.ofHom (h0Map f)
  map_id A := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext x
    rfl

private theorem h0Functor_inverts (R : Type) [Ring R] :
    (h0IsoMorphisms R).IsInvertedBy (h0Functor R) := by
  intro A B f hf
  let e : h0Obj A ≃ₗ[Rᵐᵒᵖ] h0Obj B := LinearEquiv.ofBijective (h0Map f) hf
  refine ⟨⟨ModuleCat.ofHom e.symm.toLinearMap, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    ext x
    exact e.symm_apply_apply x
  · apply ModuleCat.hom_ext
    ext x
    exact e.apply_symm_apply x

/-- `zeroToMod` as a functor `FPMod R ⥤ TwoTermComplex R`. -/
def zeroToModFunctor (R : Type) [Ring R] : FPMod R ⥤ TwoTermComplex R where
  obj := zeroToMod
  map {X Y} f := ⟨𝟙 (FPMod.zero R), f, by
    apply ModuleCat.hom_ext
    ext ⟨⟩
    change (0 : Y.toModuleCat) = f.hom 0
    exact (map_zero f.hom).symm⟩
  map_id M := by
    apply twoTerm_ext <;> rfl
  map_comp f g := by
    apply twoTerm_ext <;> rfl

/-- The natural `W`-morphism `A ⟶ zeroToMod (h0FP A)`. -/
def toZeroToMod (R : Type) [Ring R] (A : TwoTermComplex R) : A ⟶ zeroToMod (h0FP A) where
  f1 := ModuleCat.ofHom 0
  f0 := ModuleCat.ofHom (Submodule.mkQ (LinearMap.range A.d.hom))
  comm := by
    apply ModuleCat.hom_ext
    ext x
    change (0 : h0Obj A) = Submodule.mkQ (LinearMap.range A.d.hom) (A.d.hom x)
    symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

private theorem toZeroToMod_in_W {R : Type} [Ring R] (A : TwoTermComplex R) :
    h0IsoMorphisms R (toZeroToMod R A) := by
  change Function.Bijective (h0Map (toZeroToMod R A))
  have heq : toZeroToMod R A = piToZeroDiff A ≫ zeroDiffToZeroToMod A := by
    apply twoTerm_ext
    · apply ModuleCat.hom_ext; ext x; rfl
    · apply ModuleCat.hom_ext; ext x; rfl
  rw [heq]
  have hmap : h0Map (piToZeroDiff A ≫ zeroDiffToZeroToMod A) =
      (h0Map (zeroDiffToZeroToMod A)).comp (h0Map (piToZeroDiff A)) := by
    ext x
    rfl
  rw [hmap]
  exact (h0Map_zeroDiffToZeroToMod A).comp (h0Map_piToZeroDiff A)

/-- Natural isomorphism `zeroToModFunctor R ⋙ h0Functor R ≅ 𝟭 (FPMod R)`. -/
def zeroToMod_h0_iso (R : Type) [Ring R] :
    zeroToModFunctor R ⋙ h0Functor R ≅ 𝟭 (FPMod R) :=
  NatIso.ofComponents (fun M => by
    let e : h0Obj (zeroToMod M) ≃ₗ[Rᵐᵒᵖ] M.toModuleCat :=
      (Submodule.quotEquivOfEqBot (LinearMap.range (zeroToMod M).d.hom) (by
        have h0 : (zeroToMod M).d.hom = 0 := rfl
        rw [h0, LinearMap.range_zero]))
    exact ⟨ModuleCat.ofHom e.toLinearMap, ModuleCat.ofHom e.symm.toLinearMap,
      by apply ModuleCat.hom_ext; ext x; exact e.symm_apply_apply x,
      by apply ModuleCat.hom_ext; ext x; exact e.apply_symm_apply x⟩) (by
    intro M N f
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl)

/-- Equivalence between any localization `D` of `TwoTermComplex R` at `h0IsoMorphisms R`
and `FPMod R`. -/
noncomputable def h0Equiv {R : Type} [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    D ≌ FPMod R := by
  let H0 : D ⥤ FPMod R := Localization.lift (h0Functor R) (h0Functor_inverts R) Q
  let Inv : FPMod R ⥤ D := zeroToModFunctor R ⋙ Q
  have hfac : Q ⋙ H0 ≅ h0Functor R :=
    Localization.fac (h0Functor R) (h0Functor_inverts R) Q
  have counitIso : Inv ⋙ H0 ≅ 𝟭 (FPMod R) :=
    Functor.associator _ Q H0 ≪≫ Functor.isoWhiskerLeft (zeroToModFunctor R) hfac ≪≫
      zeroToMod_h0_iso R
  have qIso : Q ≅ h0Functor R ⋙ Inv :=
    NatIso.ofComponents (fun A => by
      haveI : IsIso (Q.map (toZeroToMod R A)) :=
        Localization.inverts Q (h0IsoMorphisms R) (toZeroToMod R A) (toZeroToMod_in_W A)
      let e := asIso (Q.map (toZeroToMod R A))
      exact e) (by
      intro A B f
      let h0f : h0FP A ⟶ h0FP B := (h0Functor R).map f
      let m : zeroToMod (h0FP A) ⟶ zeroToMod (h0FP B) := (zeroToModFunctor R).map h0f
      have hcomp : f ≫ toZeroToMod R B = toZeroToMod R A ≫ m := by
        apply twoTerm_ext
        · apply ModuleCat.hom_ext; ext x; rfl
        · apply ModuleCat.hom_ext; ext x; rfl
      have hQ := congrArg Q.map hcomp
      rw [Q.map_comp, Q.map_comp] at hQ
      exact hQ)
  haveI : Localization.Lifting Q (h0IsoMorphisms R) Q (𝟭 D) :=
    ⟨Functor.rightUnitor Q⟩
  haveI : Localization.Lifting Q (h0IsoMorphisms R) (h0Functor R ⋙ Inv) (H0 ⋙ Inv) :=
    ⟨(Functor.associator Q H0 Inv).symm ≪≫ Functor.isoWhiskerRight hfac Inv⟩
  have unitIso : 𝟭 D ≅ H0 ⋙ Inv :=
    Localization.liftNatIso Q (h0IsoMorphisms R) Q (h0Functor R ⋙ Inv) (𝟭 D) (H0 ⋙ Inv) qIso
  exact CategoryTheory.Equivalence.mk H0 Inv unitIso counitIso

noncomputable def h0Equiv_functor_fac {R : Type} [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    Q ⋙ (h0Equiv D Q).functor ≅ h0Functor R :=
  Localization.fac (h0Functor R) (h0Functor_inverts R) Q

/-- Dual of a finitely presentable projective right `R`-module is a projective left `R`-module. -/
theorem dual_projective {R : Type} [Ring R] (P : FPMod R)
    [Module.Projective Rᵐᵒᵖ P.toModuleCat] :
    Module.Projective R (DualLeftMod (R := R) P.toModuleCat) := by
  classical
  obtain ⟨s, hs, _⟩ := Module.FinitePresentation.out (R := Rᵐᵒᵖ) (M := P.toModuleCat)
  let p : (s →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] P.toModuleCat := Finsupp.linearCombination Rᵐᵒᵖ Subtype.val
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
    exact hs
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property p LinearMap.id hp
  let i : DualLeftMod (R := R) P.toModuleCat →ₗ[R] (s → R) := {
    toFun := fun φ idx => φ (p (Finsupp.single idx 1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let q : (s → R) →ₗ[R] DualLeftMod (R := R) P.toModuleCat := {
    toFun := fun f => {
      toFun := fun x => ∑ idx : s, f idx * ((sec x) idx).unop
      map_add' := fun x y => by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, MulOpposite.unop_add, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          MulOpposite.unop_mul, ← mul_assoc, ← Finset.sum_mul]
        rfl
    }
    map_add' := fun f g => by
      ext x
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun r f => by
      ext x
      simp [mul_assoc, Finset.mul_sum]
  }
  have hqi : q.comp i = LinearMap.id := by
    ext φ x
    change ∑ idx : s, φ (p (Finsupp.single idx 1)) * ((sec x) idx).unop = φ x
    have h1 : p (sec x) = x := LinearMap.congr_fun hsec x
    have hsec_sum : sec x = ∑ idx : s, (sec x idx) • Finsupp.single idx (1 : Rᵐᵒᵖ) := by
      ext j
      simp [Finset.sum_apply, Finsupp.single_apply]
    have hx : x = ∑ idx : s, ((sec x) idx) • p (Finsupp.single idx 1) := by
      calc x = p (sec x) := h1.symm
        _ = p (∑ idx : s, (sec x idx) • Finsupp.single idx (1 : Rᵐᵒᵖ)) := congrArg p hsec_sum
        _ = ∑ idx : s, ((sec x) idx) • p (Finsupp.single idx 1) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [map_smul]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun idx _ => rfl
  exact Module.Projective.of_split i q hqi

/-- Finite free right `R`-module `Rⁿ` packaged as an `FPMod R`. -/
def fpFinFun (R : Type) [Ring R] (n : ℕ) : FPMod R where
  toModuleCat := ModuleCat.of Rᵐᵒᵖ (Fin n → Rᵐᵒᵖ)
  fp := by
    classical
    let b : Finset (Fin n → Rᵐᵒᵖ) :=
      Finset.univ.image (fun i : Fin n => Pi.single i (1 : Rᵐᵒᵖ))
    refine ⟨b, ?_, ?_⟩
    · rw [eq_top_iff]
      intro x _
      have hx : x = ∑ i : Fin n, (x i) • Pi.single i (1 : Rᵐᵒᵖ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · have hker : LinearMap.ker (Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : b → Fin n → Rᵐᵒᵖ)) = ⊥ := by
        rw [eq_bot_iff]
        intro c hc
        rw [Submodule.mem_bot]
        by_cases hsub : Subsingleton Rᵐᵒᵖ
        · exact Subsingleton.elim c 0
        · have h10 : (1 : Rᵐᵒᵖ) ≠ 0 := by
            intro h
            apply hsub
            exact ⟨fun x y => by rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero]⟩
          ext ⟨v, hv⟩
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          have hci := congrFun hc i
          rw [Finsupp.linearCombination_apply] at hci
          have hsum_zero : c.sum (fun x a => a • x.1) = ∑ x : b, c x • x.1 :=
            Finsupp.sum_fintype c (fun x a => a • x.1) (fun x => zero_smul Rᵐᵒᵖ x.1)
          rw [hsum_zero, Finset.sum_apply] at hci
          simp only [Pi.smul_apply, smul_eq_mul] at hci
          have hsum : ∑ x : b, c x * x.1 i = c ⟨Pi.single i 1, hv⟩ := by
            rw [Finset.sum_eq_single ⟨Pi.single i 1, hv⟩]
            · simp
            · intro ⟨w, hw⟩ _ hne
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
              have hij : j ≠ i := fun h => hne (by subst h; rfl)
              simp [hij.symm]
            · intro h
              exact absurd (Finset.mem_univ _) h
          rw [hsum] at hci
          exact hci
      rw [hker]
      exact Submodule.fg_bot

/-- Every finitely presentable right `R`-module admits a projective presentation. -/
noncomputable def exists_projectivePresentation {R : Type} [Ring R] (M : FPMod R) :
    S_mo_509802.ProjectivePresentation M := by
  classical
  have hout := Module.FinitePresentation.out (R := Rᵐᵒᵖ) (M := M.toModuleCat)
  let s := hout.choose
  have hs : Submodule.span Rᵐᵒᵖ (s : Set M.toModuleCat) = ⊤ := hout.choose_spec.1
  have hker : (Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s → M.toModuleCat)).ker.FG :=
    hout.choose_spec.2
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let X0 : FPMod R := fpFinFun R (Fintype.card s)
  let p0 : X0.toModuleCat →ₗ[Rᵐᵒᵖ] M.toModuleCat := {
    toFun := fun f => ∑ i : Fin (Fintype.card s), (f i) • (e.symm i).1
    map_add' := fun f g => by
      have hadd : ∀ i, (f + g) i = f i + g i := fun _ => rfl
      simp only [hadd, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r f => by
      have hsmul : ∀ i, (r • f) i = r * f i := fun _ => rfl
      simp only [RingHom.id_apply, hsmul, mul_smul, Finset.smul_sum]
  }
  let eF : (s →₀ Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] X0.toModuleCat := {
    toFun := fun c i => c (e.symm i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun f => Finsupp.equivFunOnFinite.symm (fun x => f (e x))
    left_inv := fun c => by
      ext x
      simp
    right_inv := fun f => by
      funext i
      exact congrArg f (e.apply_symm_apply i)
  }
  have hp0_comp : p0.comp eF.toLinearMap = Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s → M.toModuleCat) := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul, p0, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (e x)]
    · have hx : (eF (Finsupp.single x (1 : Rᵐᵒᵖ))) (e x) = 1 := by
        change (Finsupp.single x (1 : Rᵐᵒᵖ)) (e.symm (e x)) = 1
        simp
      rw [e.symm_apply_apply]
      exact (congrArg (fun r => r • x.1) hx).trans (one_smul _ _)
    · intro i _ hi
      have hne : e.symm i ≠ x := fun h => hi (by rw [← h, e.apply_symm_apply])
      have hi0 : (eF (Finsupp.single x (1 : Rᵐᵒᵖ))) i = 0 := by
        change (Finsupp.single x (1 : Rᵐᵒᵖ)) (e.symm i) = 0
        simp [hne]
      exact (congrArg (fun r => r • (e.symm i).1) hi0).trans (zero_smul _ _)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hp0_surj : Function.Surjective p0 := by
    have hL : Function.Surjective (Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s → M.toModuleCat)) := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
      exact hs
    intro m
    obtain ⟨c, rfl⟩ := hL m
    refine ⟨eF c, ?_⟩
    exact (LinearMap.comp_apply p0 eF.toLinearMap c).symm.trans (LinearMap.congr_fun hp0_comp c)
  have hker_p0 : LinearMap.ker p0 =
      (LinearMap.ker (Finsupp.linearCombination Rᵐᵒᵖ (Subtype.val : s → M.toModuleCat))).map eF.toLinearMap := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hf
      refine ⟨eF.symm f, ?_, eF.apply_symm_apply f⟩
      rw [← LinearMap.congr_fun hp0_comp (eF.symm f)]
      simp [hf]
    · rintro ⟨c, hc, rfl⟩
      exact (LinearMap.comp_apply p0 eF.toLinearMap c).symm.trans
        ((LinearMap.congr_fun hp0_comp c).trans hc)
  have hker_fg : (LinearMap.ker p0).FG := by
    rw [hker_p0]
    exact hker.map eF.toLinearMap
  let t := hker_fg.choose
  have ht : Submodule.span Rᵐᵒᵖ (t : Set X0.toModuleCat) = LinearMap.ker p0 := hker_fg.choose_spec
  let et : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  let X1 : FPMod R := fpFinFun R (Fintype.card t)
  let d0 : X1.toModuleCat →ₗ[Rᵐᵒᵖ] X0.toModuleCat := {
    toFun := fun g => ∑ j : Fin (Fintype.card t), (g j) • (et.symm j).1
    map_add' := fun f g => by
      have hadd : ∀ j, (f + g) j = f j + g j := fun _ => rfl
      simp only [hadd, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r f => by
      have hsmul : ∀ j, (r • f) j = r * f j := fun _ => rfl
      simp only [RingHom.id_apply, hsmul, mul_smul, Finset.smul_sum]
  }
  have h_range_eq_ker : LinearMap.range d0 = LinearMap.ker p0 := by
    rw [← ht]
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      change ∑ j : Fin (Fintype.card t), (g j) • (et.symm j).1 ∈ Submodule.span Rᵐᵒᵖ (t : Set X0.toModuleCat)
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (et.symm j).2
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        refine ⟨Pi.single (et ⟨y, hy⟩) 1, ?_⟩
        simp only [d0, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (et ⟨y, hy⟩)]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h
          exact absurd (Finset.mem_univ _) h
      | zero => exact ⟨0, map_zero d0⟩
      | add a b _ _ ha hb =>
        obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        exact ⟨u + v, map_add d0 u v⟩
      | smul r a _ ha =>
        obtain ⟨u, rfl⟩ := ha
        exact ⟨r • u, map_smul d0 r u⟩
  let C : TwoTermComplex R := { X1 := X1, X0 := X0, d := ModuleCat.ofHom d0 }
  have h0eq : h0Obj C ≃ₗ[Rᵐᵒᵖ] M.toModuleCat :=
    (Submodule.quotEquivOfEq (LinearMap.range d0) (LinearMap.ker p0) h_range_eq_ker).trans
      (LinearMap.quotKerEquivOfSurjective p0 hp0_surj)
  exact {
    complex := C
    proj1 := (inferInstance : Module.Projective Rᵐᵒᵖ (Fin (Fintype.card t) → Rᵐᵒᵖ))
    proj0 := (inferInstance : Module.Projective Rᵐᵒᵖ (Fin (Fintype.card s) → Rᵐᵒᵖ))
    h0Equiv := h0eq
  }

/-- The canonical isomorphism `h0FP P.complex ≅ M` associated to a projective presentation. -/
def h0ProjFP {R : Type} [Ring R] {M : FPMod R} (P : S_mo_509802.ProjectivePresentation M) :
    h0FP P.complex ≅ M where
  hom := ModuleCat.ofHom P.h0Equiv.toLinearMap
  inv := ModuleCat.ofHom P.h0Equiv.symm.toLinearMap
  hom_inv_id := by
    apply ModuleCat.hom_ext
    ext x
    exact P.h0Equiv.symm_apply_apply x
  inv_hom_id := by
    apply ModuleCat.hom_ext
    ext x
    exact P.h0Equiv.apply_symm_apply x

private theorem h0ProjFP_inv_hom_apply {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) (x : (h0FP P.complex).toModuleCat) :
    (h0ProjFP P).inv.hom ((h0ProjFP P).hom.hom x) = x :=
  congrArg (fun φ : h0FP P.complex ⟶ h0FP P.complex => φ.hom x) (h0ProjFP P).hom_inv_id

private theorem h0ProjFP_hom_inv_apply {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) (x : M.toModuleCat) :
    (h0ProjFP P).hom.hom ((h0ProjFP P).inv.hom x) = x :=
  congrArg (fun φ : M ⟶ M => φ.hom x) (h0ProjFP P).inv_hom_id

/-- Lift a morphism `α : M ⟶ h0FP C` to a chain map `P.complex ⟶ C`. -/
noncomputable def liftComplexMap {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) {C : TwoTermComplex R} (α : M ⟶ h0FP C) :
    P.complex ⟶ C := by
  classical
  letI : Module.Projective Rᵐᵒᵖ P.complex.X0.toModuleCat := P.proj0
  letI : Module.Projective Rᵐᵒᵖ P.complex.X1.toModuleCat := P.proj1
  let qC : C.X0.toModuleCat →ₗ[Rᵐᵒᵖ] (h0FP C).toModuleCat := Submodule.mkQ (LinearMap.range C.d.hom)
  let target0 : P.complex.X0.toModuleCat →ₗ[Rᵐᵒᵖ] (h0FP C).toModuleCat :=
    (α.hom.comp P.h0Equiv.toLinearMap).comp (Submodule.mkQ (LinearMap.range P.complex.d.hom))
  have hex0 := Module.projective_lifting_property qC target0 (Submodule.mkQ_surjective _)
  let f0 := hex0.choose
  have hf0 : qC.comp f0 = target0 := hex0.choose_spec
  have hf1_mem : ∀ x : P.complex.X1.toModuleCat, f0 (P.complex.d.hom x) ∈ LinearMap.range C.d.hom := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    change qC (f0 (P.complex.d.hom x)) = 0
    have hq := (LinearMap.comp_apply qC f0 (P.complex.d.hom x)).symm.trans
      (LinearMap.congr_fun hf0 (P.complex.d.hom x))
    rw [hq]
    have hx0 : Submodule.Quotient.mk (p := LinearMap.range P.complex.d.hom) (P.complex.d.hom x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    change α.hom (P.h0Equiv (Submodule.Quotient.mk (P.complex.d.hom x))) = 0
    rw [hx0, map_zero, map_zero]
  let target1 : P.complex.X1.toModuleCat →ₗ[Rᵐᵒᵖ] LinearMap.range C.d.hom :=
    (f0.comp P.complex.d.hom).codRestrict (LinearMap.range C.d.hom) hf1_mem
  have hdC_surj : Function.Surjective C.d.hom.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hex1 := Module.projective_lifting_property C.d.hom.rangeRestrict target1 hdC_surj
  let f1 := hex1.choose
  have hf1 : C.d.hom.rangeRestrict.comp f1 = target1 := hex1.choose_spec
  exact ⟨ModuleCat.ofHom f1, ModuleCat.ofHom f0, by
    apply ModuleCat.hom_ext
    ext x
    change C.d.hom (f1 x) = f0 (P.complex.d.hom x)
    have h := congrArg Subtype.val (LinearMap.congr_fun hf1 x)
    simpa [target1] using h⟩

theorem h0Functor_liftComplexMap {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) {C : TwoTermComplex R} (α : M ⟶ h0FP C) :
    (h0Functor R).map (liftComplexMap P α) = (h0ProjFP P).hom ≫ α := by
  classical
  let : Module.Projective Rᵐᵒᵖ P.complex.X0.toModuleCat := P.proj0
  let : Module.Projective Rᵐᵒᵖ P.complex.X1.toModuleCat := P.proj1
  let qC : C.X0.toModuleCat →ₗ[Rᵐᵒᵖ] (h0FP C).toModuleCat := Submodule.mkQ (LinearMap.range C.d.hom)
  let target0 : P.complex.X0.toModuleCat →ₗ[Rᵐᵒᵖ] (h0FP C).toModuleCat :=
    (α.hom.comp P.h0Equiv.toLinearMap).comp (Submodule.mkQ (LinearMap.range P.complex.d.hom))
  have hf0 := (Module.projective_lifting_property qC target0 (Submodule.mkQ_surjective _)).choose_spec
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (LinearMap.range P.complex.d.hom) x
  change ((h0Functor R).map (liftComplexMap P α)).hom x = ((h0ProjFP P).hom ≫ α).hom x
  rw [← hy]
  exact (LinearMap.comp_apply qC _ y).symm.trans (LinearMap.congr_fun hf0 y)

/-- Any two chain maps from a projective presentation inducing the same map on `H₀`
become equal after applying `T` and quotienting into `StableModCat R`. -/
theorem stable_lift_indep {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) {C : TwoTermComplex R}
    (f g : P.complex ⟶ C) (hfg : (h0Functor R).map f = (h0Functor R).map g) :
    (stableQuotient R).map ((T R).map f.op) = (stableQuotient R).map ((T R).map g.op) := by
  classical
  apply CategoryTheory.Quotient.sound
  show FactorsThroughProjective ((T R).map f.op - (T R).map g.op)
  let : Module.Projective Rᵐᵒᵖ P.complex.X0.toModuleCat := P.proj0
  let : Module.Projective Rᵐᵒᵖ P.complex.X1.toModuleCat := P.proj1
  let df0 : P.complex.X0.toModuleCat →ₗ[Rᵐᵒᵖ] C.X0.toModuleCat := f.f0.hom - g.f0.hom
  let df1 : P.complex.X1.toModuleCat →ₗ[Rᵐᵒᵖ] C.X1.toModuleCat := f.f1.hom - g.f1.hom
  have hdf0_mem : ∀ x : P.complex.X0.toModuleCat, df0 x ∈ LinearMap.range C.d.hom := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    have hx := congrArg (fun φ : h0FP P.complex ⟶ h0FP C => φ.hom (Submodule.Quotient.mk x)) hfg
    change Submodule.Quotient.mk (f.f0.hom x - g.f0.hom x) = 0
    rw [Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hx
  let target : P.complex.X0.toModuleCat →ₗ[Rᵐᵒᵖ] LinearMap.range C.d.hom :=
    df0.codRestrict (LinearMap.range C.d.hom) hdf0_mem
  have hdC_surj : Function.Surjective C.d.hom.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property C.d.hom.rangeRestrict target hdC_surj
  have h_eq : C.d.hom.comp h = df0 := by
    ext x
    have := congrArg Subtype.val (LinearMap.congr_fun hh x)
    simpa [target] using this
  let k : P.complex.X1.toModuleCat →ₗ[Rᵐᵒᵖ] C.X1.toModuleCat :=
    df1 - h.comp P.complex.d.hom
  have hCk : C.d.hom.comp k = 0 := by
    ext x
    simp only [k, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply,
      sub_eq_zero]
    have hcomm_f := congrArg (fun φ : P.complex.X1.toModuleCat ⟶ C.X0.toModuleCat => φ.hom x) f.comm
    have hcomm_g := congrArg (fun φ : P.complex.X1.toModuleCat ⟶ C.X0.toModuleCat => φ.hom x) g.comm
    have hf1 : (f.f1 ≫ C.d : P.complex.X1.toModuleCat ⟶ C.X0.toModuleCat).hom x = C.d.hom (f.f1.hom x) := rfl
    have hf2 : (P.complex.d ≫ f.f0 : P.complex.X1.toModuleCat ⟶ C.X0.toModuleCat).hom x = f.f0.hom (P.complex.d.hom x) := rfl
    have hg1 : (g.f1 ≫ C.d : P.complex.X1.toModuleCat ⟶ C.X0.toModuleCat).hom x = C.d.hom (g.f1.hom x) := rfl
    have hg2 : (P.complex.d ≫ g.f0 : P.complex.X1.toModuleCat ⟶ C.X0.toModuleCat).hom x = g.f0.hom (P.complex.d.hom x) := rfl
    have hdf_comm : C.d.hom (df1 x) = df0 (P.complex.d.hom x) := by
      simp only [df1, df0, LinearMap.sub_apply, map_sub]
      rw [hf1.symm.trans hcomm_f |>.trans hf2, hg1.symm.trans hcomm_g |>.trans hg2]
    rw [hdf_comm, ← LinearMap.congr_fun h_eq (P.complex.d.hom x)]
    rfl
  let dualK : DualLeftMod (R := R) C.X1.toModuleCat →ₗ[R] DualLeftMod (R := R) P.complex.X1.toModuleCat := {
    toFun := fun ψ => ψ.comp k
    map_add' := fun _ _ => by ext x; rfl
    map_smul' := fun _ _ => by ext x; rfl
  }
  have hker_dualK : LinearMap.range (dualMap C.d) ≤ LinearMap.ker dualK := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    ext x
    change φ (C.d.hom (k x)) = 0
    have := LinearMap.congr_fun hCk x
    rw [LinearMap.comp_apply] at this
    rw [this]
    exact map_zero φ
  let ProjMod : ModuleCat.{0} R := ModuleCat.of R (DualLeftMod (R := R) P.complex.X1.toModuleCat)
  have : Module.Projective R ProjMod := dual_projective P.complex.X1
  let u : (T R).obj (op C) ⟶ ProjMod :=
    ModuleCat.ofHom (Submodule.liftQ (LinearMap.range (dualMap C.d)) dualK hker_dualK)
  let v : ProjMod ⟶ (T R).obj (op P.complex) :=
    ModuleCat.ofHom (Submodule.mkQ (LinearMap.range (dualMap P.complex.d)))
  refine ⟨ProjMod, this, u, v, ?_⟩
  apply ModuleCat.hom_ext
  ext y
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (dualMap C.d)) y
  have hlhs : ((T R).map f.op - (T R).map g.op).hom (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk (dualMap f.f1 ψ - dualMap g.f1 ψ) := by
    have hsub : ((T R).map f.op - (T R).map g.op).hom (Submodule.Quotient.mk ψ) =
        ((T R).map f.op).hom (Submodule.Quotient.mk ψ) -
          ((T R).map g.op).hom (Submodule.Quotient.mk ψ) := rfl
    have ha : ((T R).map f.op).hom (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk (dualMap f.f1 ψ) := rfl
    have hb : ((T R).map g.op).hom (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk (dualMap g.f1 ψ) := rfl
    have hmk : (Submodule.Quotient.mk (dualMap f.f1 ψ) : (T R).obj (op P.complex)) -
        Submodule.Quotient.mk (dualMap g.f1 ψ) =
        Submodule.Quotient.mk (dualMap f.f1 ψ - dualMap g.f1 ψ) :=
      (map_sub (Submodule.mkQ (LinearMap.range (dualMap P.complex.d)))
        (dualMap f.f1 ψ) (dualMap g.f1 ψ)).symm
    exact hsub.trans (by rw [ha, hb]; exact hmk)
  have hrhs : (u ≫ v).hom (Submodule.Quotient.mk ψ) = Submodule.Quotient.mk (ψ.comp k) := rfl
  change ((T R).map f.op - (T R).map g.op).hom (Submodule.Quotient.mk ψ) =
      (u ≫ v).hom (Submodule.Quotient.mk ψ)
  rw [hlhs, hrhs]
  change (Submodule.Quotient.mk (dualMap f.f1 ψ - dualMap g.f1 ψ) :
      DualLeftMod (R := R) P.complex.X1.toModuleCat ⧸ LinearMap.range (dualMap P.complex.d)) =
    Submodule.Quotient.mk (ψ.comp k)
  rw [Submodule.Quotient.eq]
  refine ⟨ψ.comp h, ?_⟩
  ext x
  simp [k, df1, dualMap, LinearMap.sub_apply]

/-- Chosen projective presentation for each `M : FPMod R`. -/
noncomputable def chosenPres {R : Type} [Ring R] (M : FPMod R) : S_mo_509802.ProjectivePresentation M :=
  exists_projectivePresentation M

/-- Lift `g : M ⟶ N` in `FPMod R` to a chain map `(chosenPres M).complex ⟶ (chosenPres N).complex`. -/
noncomputable def liftToChosen {R : Type} [Ring R] {M N : FPMod R} (g : M ⟶ N) :
    (chosenPres M).complex ⟶ (chosenPres N).complex :=
  liftComplexMap (chosenPres M) (g ≫ (h0ProjFP (chosenPres N)).inv)

theorem h0Functor_liftToChosen {R : Type} [Ring R] {M N : FPMod R} (g : M ⟶ N) :
    (h0Functor R).map (liftToChosen g) =
      (h0ProjFP (chosenPres M)).hom ≫ g ≫ (h0ProjFP (chosenPres N)).inv :=
  h0Functor_liftComplexMap (chosenPres M) (g ≫ (h0ProjFP (chosenPres N)).inv)

/-- The Auslander transpose functor `F_bar : (FPMod R)ᵒᵖ ⥤ StableModCat R`. -/
noncomputable def stableTransposeFunctor (R : Type) [Ring R] : (FPMod R)ᵒᵖ ⥤ StableModCat R where
  obj M := (stableQuotient R).obj ((T R).obj (op (chosenPres M.unop).complex))
  map {M N} g := (stableQuotient R).map ((T R).map (liftToChosen g.unop).op)
  map_id M := by
    have hid0 : (h0Functor R).map (liftToChosen (𝟙 M.unop)) =
        (h0Functor R).map (𝟙 (chosenPres M.unop).complex) := by
      rw [h0Functor_liftToChosen, Category.id_comp, Iso.hom_inv_id]
      exact ((h0Functor R).map_id _).symm
    have h := stable_lift_indep (chosenPres M.unop) (liftToChosen (𝟙 M.unop))
      (𝟙 (chosenPres M.unop).complex) hid0
    change (stableQuotient R).map ((T R).map (liftToChosen (𝟙 M.unop)).op) = _
    rw [h, op_id, (T R).map_id, (stableQuotient R).map_id]
  map_comp {X Y Z} g h := by
    have heq : (h0Functor R).map (liftToChosen (h.unop ≫ g.unop)) =
        (h0Functor R).map (liftToChosen h.unop ≫ liftToChosen g.unop) := by
      rw [h0Functor_liftToChosen, (h0Functor R).map_comp, h0Functor_liftToChosen,
        h0Functor_liftToChosen]
      apply ModuleCat.hom_ext
      ext x
      change (h0ProjFP (chosenPres X.unop)).inv.hom
          (g.unop.hom (h.unop.hom ((h0ProjFP (chosenPres Z.unop)).hom.hom x))) =
        (h0ProjFP (chosenPres X.unop)).inv.hom (g.unop.hom ((chosenPres Y.unop).h0Equiv
          ((chosenPres Y.unop).h0Equiv.symm
            (h.unop.hom ((h0ProjFP (chosenPres Z.unop)).hom.hom x)))))
      rw [(chosenPres Y.unop).h0Equiv.apply_symm_apply]
    have hs := stable_lift_indep (chosenPres Z.unop) (liftToChosen (h.unop ≫ g.unop))
      (liftToChosen h.unop ≫ liftToChosen g.unop) heq
    change (stableQuotient R).map ((T R).map (liftToChosen (h.unop ≫ g.unop)).op) = _
    rw [hs, op_comp, (T R).map_comp, (stableQuotient R).map_comp]

/-- Every projective presentation of `M` computes `stableTransposeFunctor.obj (op M)` in `StableModCat R`. -/
noncomputable def stablePresIso {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) :
    (stableQuotient R).obj ((T R).obj (op P.complex)) ≅
      (stableTransposeFunctor R).obj (op M) := by
  let u : P.complex ⟶ (chosenPres M).complex :=
    liftComplexMap P (h0ProjFP (chosenPres M)).inv
  let v : (chosenPres M).complex ⟶ P.complex :=
    liftComplexMap (chosenPres M) (h0ProjFP P).inv
  have huv : (h0Functor R).map (u ≫ v) = (h0Functor R).map (𝟙 P.complex) := by
    rw [(h0Functor R).map_comp, h0Functor_liftComplexMap, h0Functor_liftComplexMap,
      (h0Functor R).map_id]
    apply ModuleCat.hom_ext
    ext x
    exact (congrArg (fun z => (h0ProjFP P).inv.hom z) (h0ProjFP_hom_inv_apply (chosenPres M) _)).trans
      (h0ProjFP_inv_hom_apply P x)
  have hvu : (h0Functor R).map (v ≫ u) = (h0Functor R).map (𝟙 (chosenPres M).complex) := by
    rw [(h0Functor R).map_comp, h0Functor_liftComplexMap, h0Functor_liftComplexMap,
      (h0Functor R).map_id]
    apply ModuleCat.hom_ext
    ext x
    exact (congrArg (fun z => (h0ProjFP (chosenPres M)).inv.hom z) (h0ProjFP_hom_inv_apply P _)).trans
      (h0ProjFP_inv_hom_apply (chosenPres M) x)
  have h1 := stable_lift_indep P (u ≫ v) (𝟙 P.complex) huv
  have h2 := stable_lift_indep (chosenPres M) (v ≫ u) (𝟙 (chosenPres M).complex) hvu
  exact {
    hom := (stableQuotient R).map ((T R).map v.op)
    inv := (stableQuotient R).map ((T R).map u.op)
    hom_inv_id := by
      change (stableQuotient R).map ((T R).map v.op) ≫
        (stableQuotient R).map ((T R).map u.op) =
        𝟙 ((stableQuotient R).obj ((T R).obj (op P.complex)))
      rw [← (stableQuotient R).map_comp, ← (T R).map_comp, ← op_comp, h1, op_id,
        (T R).map_id, (stableQuotient R).map_id]
    inv_hom_id := by
      change (stableQuotient R).map ((T R).map u.op) ≫
        (stableQuotient R).map ((T R).map v.op) =
        𝟙 ((stableQuotient R).obj ((T R).obj (op (chosenPres M).complex)))
      rw [← (stableQuotient R).map_comp, ← (T R).map_comp, ← op_comp, h2, op_id,
        (T R).map_id, (stableQuotient R).map_id]
  }

/-- Natural comparison `T R ⋙ stableQuotient R ⟶ (h0Functor R).op ⋙ stableTransposeFunctor R`. -/
noncomputable def stableTransposeLift (R : Type) [Ring R] :
    T R ⋙ stableQuotient R ⟶ (h0Functor R).op ⋙ stableTransposeFunctor R where
  app C := (stableQuotient R).map ((T R).map (liftComplexMap (chosenPres (h0FP C.unop)) (𝟙 (h0FP C.unop))).op)
  naturality A B f := by
    let cA := liftComplexMap (chosenPres (h0FP A.unop)) (𝟙 (h0FP A.unop))
    let cB := liftComplexMap (chosenPres (h0FP B.unop)) (𝟙 (h0FP B.unop))
    let fH : h0FP B.unop ⟶ h0FP A.unop := (h0Functor R).map f.unop
    have hcomp : (h0Functor R).map (cB ≫ f.unop) =
        (h0Functor R).map (liftToChosen fH ≫ cA) := by
      rw [(h0Functor R).map_comp, (h0Functor R).map_comp]
      dsimp only [cA, cB]
      rw [h0Functor_liftComplexMap, h0Functor_liftComplexMap, h0Functor_liftToChosen]
      apply ModuleCat.hom_ext
      ext x
      change fH.hom ((chosenPres (h0FP B.unop)).h0Equiv x) =
        (chosenPres (h0FP A.unop)).h0Equiv ((chosenPres (h0FP A.unop)).h0Equiv.symm
          (fH.hom ((chosenPres (h0FP B.unop)).h0Equiv x)))
      rw [(chosenPres (h0FP A.unop)).h0Equiv.apply_symm_apply]
    have hs := stable_lift_indep (chosenPres (h0FP B.unop)) (cB ≫ f.unop)
      (liftToChosen fH ≫ cA) hcomp
    change (stableQuotient R).map ((T R).map f.unop.op) ≫
        (stableQuotient R).map ((T R).map cB.op) =
      (stableQuotient R).map ((T R).map cA.op) ≫
        (stableQuotient R).map ((T R).map (liftToChosen fH).op)
    rw [← (stableQuotient R).map_comp, ← (T R).map_comp, ← op_comp,
      ← (stableQuotient R).map_comp, ← (T R).map_comp, ← op_comp, hs]

theorem isIso_stableTransposeLift_at_pres {R : Type} [Ring R] {M : FPMod R}
    (P : S_mo_509802.ProjectivePresentation M) :
    IsIso ((stableTransposeLift R).app (op P.complex)) := by
  let cP := liftComplexMap (chosenPres (h0FP P.complex)) (𝟙 (h0FP P.complex))
  let dP := liftComplexMap P ((h0ProjFP P).inv ≫ (h0ProjFP (chosenPres (h0FP P.complex))).inv)
  have h1 : (h0Functor R).map (cP ≫ dP) = (h0Functor R).map (𝟙 (chosenPres (h0FP P.complex)).complex) := by
    rw [(h0Functor R).map_comp, h0Functor_liftComplexMap, h0Functor_liftComplexMap,
      (h0Functor R).map_id]
    apply ModuleCat.hom_ext
    ext x
    change (h0ProjFP (chosenPres (h0FP P.complex))).inv.hom
        ((h0ProjFP P).inv.hom ((h0ProjFP P).hom.hom
          ((h0ProjFP (chosenPres (h0FP P.complex))).hom.hom x))) = x
    rw [h0ProjFP_inv_hom_apply]
    exact h0ProjFP_inv_hom_apply (chosenPres (h0FP P.complex)) x
  have h2 : (h0Functor R).map (dP ≫ cP) = (h0Functor R).map (𝟙 P.complex) := by
    rw [(h0Functor R).map_comp, h0Functor_liftComplexMap, h0Functor_liftComplexMap,
      (h0Functor R).map_id]
    apply ModuleCat.hom_ext
    ext x
    change (h0ProjFP (chosenPres (h0FP P.complex))).hom.hom
        ((h0ProjFP (chosenPres (h0FP P.complex))).inv.hom
          ((h0ProjFP P).inv.hom ((h0ProjFP P).hom.hom x))) = x
    rw [h0ProjFP_hom_inv_apply]
    exact h0ProjFP_inv_hom_apply P x
  have hs1 := stable_lift_indep (chosenPres (h0FP P.complex)) (cP ≫ dP)
    (𝟙 (chosenPres (h0FP P.complex)).complex) h1
  have hs2 := stable_lift_indep P (dP ≫ cP) (𝟙 P.complex) h2
  refine ⟨⟨(stableQuotient R).map ((T R).map dP.op), ?_, ?_⟩⟩
  · change (stableQuotient R).map ((T R).map cP.op) ≫
      (stableQuotient R).map ((T R).map dP.op) = 𝟙 _
    rw [← (stableQuotient R).map_comp, ← (T R).map_comp, ← op_comp, hs2, op_id,
      (T R).map_id, (stableQuotient R).map_id]
  · change (stableQuotient R).map ((T R).map dP.op) ≫
      (stableQuotient R).map ((T R).map cP.op) = 𝟙 _
    rw [← (stableQuotient R).map_comp, ← (T R).map_comp, ← op_comp, hs1, op_id,
      (T R).map_id, (stableQuotient R).map_id]

/-- Part 3: in `StableModCat R`, `T R ⋙ stableQuotient R` admits a pointwise left Kan extension
computing `S(Tr(M))` at every `zeroToMod M` and every projective presentation of `M`. -/
theorem part3 (R : Type) [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    ∃ (RTs : Dᵒᵖ ⥤ StableModCat R) (αs : T R ⋙ stableQuotient R ⟶ Q.op ⋙ RTs),
      Nonempty ((Functor.LeftExtension.mk RTs αs).IsPointwiseLeftKanExtension) ∧
      RTs.IsLeftKanExtension αs ∧
      ∀ (M : FPMod R) (P : S_mo_509802.ProjectivePresentation M),
        Nonempty (RTs.obj (op (Q.obj (zeroToMod M))) ≅
          (stableQuotient R).obj ((T R).obj (op P.complex))) := by
  let E := h0Equiv D Q
  have hfac : Q ⋙ E.functor ≅ h0Functor R := h0Equiv_functor_fac D Q
  let hfacOp : (h0Functor R).op ≅ Q.op ⋙ E.functor.op := {
    hom := NatTrans.op hfac.hom
    inv := NatTrans.op hfac.inv
    hom_inv_id := by
      apply NatTrans.ext
      funext A
      exact congrArg Quiver.Hom.op (hfac.inv_hom_id_app A.unop)
    inv_hom_id := by
      apply NatTrans.ext
      funext A
      exact congrArg Quiver.Hom.op (hfac.hom_inv_id_app A.unop)
  }
  let RTs : Dᵒᵖ ⥤ StableModCat R := E.functor.op ⋙ stableTransposeFunctor R
  let αs : T R ⋙ stableQuotient R ⟶ Q.op ⋙ RTs :=
    stableTransposeLift R ≫
      Functor.whiskerRight hfacOp.hom (stableTransposeFunctor R) ≫
      (Functor.associator Q.op E.functor.op (stableTransposeFunctor R)).hom
  let Ext : Q.op.LeftExtension (T R ⋙ stableQuotient R) :=
    Functor.LeftExtension.mk RTs αs
  have hpw : Ext.IsPointwiseLeftKanExtension := fun d => by
    let M : FPMod R := E.functor.obj d.unop
    let P := chosenPres M
    let toProj : P.complex ⟶ zeroToMod M :=
      liftComplexMap P ((zeroToMod_h0_iso R).inv.app M)
    have htoProj_W : h0IsoMorphisms R toProj := by
      change Function.Bijective (h0Map toProj)
      have heq : (h0Functor R).map toProj =
          (h0ProjFP P).hom ≫ (zeroToMod_h0_iso R).inv.app M :=
        h0Functor_liftComplexMap P ((zeroToMod_h0_iso R).inv.app M)
      let g : h0FP (zeroToMod M) ⟶ h0FP P.complex :=
        (zeroToMod_h0_iso R).hom.app M ≫ (h0ProjFP P).inv
      have hfg : ((h0Functor R).map toProj) ≫ g = 𝟙 (h0FP P.complex) := by
        rw [heq]
        apply ModuleCat.hom_ext
        ext x
        have hcomp : ((zeroToMod_h0_iso R).hom.app M).hom
            (((zeroToMod_h0_iso R).inv.app M).hom ((h0ProjFP P).hom.hom x)) = (h0ProjFP P).hom.hom x :=
          congrArg (fun φ : M ⟶ M => φ.hom ((h0ProjFP P).hom.hom x))
            ((zeroToMod_h0_iso R).inv_hom_id_app M)
        exact (congrArg (fun z => (h0ProjFP P).inv.hom z) hcomp).trans (h0ProjFP_inv_hom_apply P x)
      have hgf : g ≫ ((h0Functor R).map toProj) = 𝟙 (h0FP (zeroToMod M)) := by
        rw [heq]
        apply ModuleCat.hom_ext
        ext x
        have hcomp : ((zeroToMod_h0_iso R).inv.app M).hom
            (((zeroToMod_h0_iso R).hom.app M).hom x) = x :=
          congrArg (fun φ : (zeroToModFunctor R ⋙ h0Functor R).obj M ⟶
              (zeroToModFunctor R ⋙ h0Functor R).obj M => φ.hom x)
            ((zeroToMod_h0_iso R).hom_inv_id_app M)
        exact (congrArg (fun z => ((zeroToMod_h0_iso R).inv.app M).hom z)
          (h0ProjFP_hom_inv_apply P _)).trans hcomp
      refine Function.bijective_iff_has_inverse.mpr ⟨g.hom, ?_, ?_⟩
      · intro x
        exact congrArg (fun φ : h0FP P.complex ⟶ h0FP P.complex => φ.hom x) hfg
      · intro x
        exact congrArg (fun φ : h0FP (zeroToMod M) ⟶ h0FP (zeroToMod M) => φ.hom x) hgf
    haveI : IsIso (Q.map toProj) :=
      Localization.inverts Q (h0IsoMorphisms R) toProj htoProj_W
    let invToProj := inv (Q.map toProj)
    haveI : IsIso (E.unit.app d.unop) := inferInstance
    let unitApp : d.unop ⟶ Q.obj (zeroToMod M) := E.unit.app d.unop
    let q0_unop : d.unop ⟶ Q.obj P.complex := unitApp ≫ invToProj
    haveI : IsIso q0_unop :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstance : IsIso (E.unit.app d.unop))
        (inferInstance : IsIso invToProj)
    let q0 : Q.op.obj (op P.complex) ⟶ d := q0_unop.op
    haveI : IsIso q0 := inferInstance
    let j0 : CostructuredArrow Q.op d := CostructuredArrow.mk q0
    haveI : IsIso ((stableTransposeLift R).app (op P.complex)) :=
      isIso_stableTransposeLift_at_pres P
    haveI : IsIso (αs.app (op P.complex)) := by
      dsimp [αs]
      infer_instance
    haveI : IsIso ((Ext.coconeAt d).ι.app j0) := by
      change IsIso (αs.app (op P.complex) ≫ RTs.map q0)
      infer_instance
    let u0 := asIso ((Ext.coconeAt d).ι.app j0)
    refine Limits.IsColimit.mk (fun s => u0.inv ≫ s.ι.app j0) ?_ ?_
    · intro s j
      let C : TwoTermComplex R := j.left.unop
      let φ : Q.obj P.complex ⟶ Q.obj C := inv q0_unop ≫ j.hom.unop
      let ψ : h0FP P.complex ⟶ h0FP C :=
        hfac.inv.app P.complex ≫ E.functor.map φ ≫ hfac.hom.app C
      let f : P.complex ⟶ C := liftComplexMap P ((h0ProjFP P).inv ≫ ψ)
      have hf_h0 : (h0Functor R).map f = ψ := by
        rw [h0Functor_liftComplexMap, Iso.hom_inv_id_assoc]
      have hQ_f : Q.map f = φ := by
        apply E.functor.map_injective
        have heq1 : E.functor.map (Q.map f) =
            hfac.hom.app P.complex ≫ (h0Functor R).map f ≫ hfac.inv.app C := by
          have hn := hfac.hom.naturality f
          have := congrArg (fun t => t ≫ hfac.inv.app C) hn
          simp only [Functor.comp_map, Category.assoc] at this
          rw [hfac.hom_inv_id_app C, Category.comp_id] at this
          exact this
        rw [heq1, hf_h0]
        apply ModuleCat.hom_ext
        ext x
        have hP : (hfac.inv.app P.complex).hom ((hfac.hom.app P.complex).hom x) = x :=
          congrArg (fun η : (Q ⋙ E.functor).obj P.complex ⟶ (Q ⋙ E.functor).obj P.complex =>
            η.hom x) (hfac.hom_inv_id_app P.complex)
        have hC (y : (Q ⋙ E.functor).obj C |>.toModuleCat) :
            (hfac.inv.app C).hom ((hfac.hom.app C).hom y) = y :=
          congrArg (fun η : (Q ⋙ E.functor).obj C ⟶ (Q ⋙ E.functor).obj C => η.hom y)
            (hfac.hom_inv_id_app C)
        change (hfac.inv.app C).hom ((hfac.hom.app C).hom ((E.functor.map φ).hom
          ((hfac.inv.app P.complex).hom ((hfac.hom.app P.complex).hom x)))) =
          (E.functor.map φ).hom x
        rw [hP, hC]
      have hw_hom : Q.op.map f.op ≫ j0.hom = j.hom := by
        apply Quiver.Hom.unop_inj
        change q0_unop ≫ Q.map f = j.hom.unop
        rw [hQ_f]
        simp [φ]
      let w : j ⟶ j0 := CostructuredArrow.homMk f.op hw_hom
      have hcw := (Ext.coconeAt d).w w
      have hsw := s.w w
      rw [← hcw, Category.assoc]
      have hu : (Ext.coconeAt d).ι.app j0 ≫ u0.inv = 𝟙 _ := u0.hom_inv_id
      rw [← Category.assoc ((Ext.coconeAt d).ι.app j0) u0.inv (s.ι.app j0), hu, Category.id_comp]
      exact hsw
    · intro s m hm
      have hm0 : u0.hom ≫ m = s.ι.app j0 := hm j0
      rw [← hm0, Iso.inv_hom_id_assoc]
  refine ⟨RTs, αs, ⟨hpw⟩, hpw.isLeftKanExtension, ?_⟩
  intro M P
  let M' := E.functor.obj (Q.obj (zeroToMod M))
  have isoM : M' ≅ M := (hfac.app (zeroToMod M)) ≪≫ ((zeroToMod_h0_iso R).app M)
  have isoBar : (stableTransposeFunctor R).obj (op M') ≅
      (stableTransposeFunctor R).obj (op M) :=
    (stableTransposeFunctor R).mapIso isoM.symm.op
  exact ⟨isoBar ≪≫ (stablePresIso P).symm⟩

end EquivalenceAndPart3

section Part2

/-- Explicit two-term complex `ℤ →[· 2] ℤ` presenting `ℤ / 2ℤ`. -/
def zMod2Complex : TwoTermComplex ℤ where
  X1 := fpFinFun ℤ 1
  X0 := fpFinFun ℤ 1
  d := ModuleCat.ofHom (2 • LinearMap.id)

/-- Canonical projective presentation of `h0FP zMod2Complex`. -/
def zMod2Pres : S_mo_509802.ProjectivePresentation (h0FP zMod2Complex) where
  complex := zMod2Complex
  proj1 := (inferInstance : Module.Projective ℤᵐᵒᵖ (Fin 1 → ℤᵐᵒᵖ))
  proj0 := (inferInstance : Module.Projective ℤᵐᵒᵖ (Fin 1 → ℤᵐᵒᵖ))
  h0Equiv := LinearEquiv.refl ℤᵐᵒᵖ (h0Obj zMod2Complex)

/-- Any projective `ℤ`-module is 2-torsion-free. -/
theorem two_smul_eq_zero_of_projective {P : Type} [AddCommGroup P] [Module ℤ P]
    [hP : Module.Projective ℤ P] {y : P} (hy : (2 : ℤ) • y = 0) : y = 0 := by
  obtain ⟨s, hs⟩ := hP.out
  have hsy : (2 : ℤ) • s y = 0 := by
    rw [two_zsmul] at hy ⊢
    rw [← map_add, hy, map_zero]
  have hs0 : s y = 0 := by
    ext x
    have hx := congrArg (fun f : P →₀ ℤ => f x) hsy
    change 2 * (s y x) = 0 at hx
    exact (mul_eq_zero.mp hx).resolve_left (by decide)
  calc y = Finsupp.linearCombination ℤ id (s y) := (hs y).symm
    _ = 0 := by rw [hs0, map_zero]

/-- The Auslander transpose of `zMod2Complex` does not have identity factoring through a projective. -/
theorem not_factorsThroughProj_zMod2 :
    ¬ FactorsThroughProjective (𝟙 ((T ℤ).obj (op zMod2Complex))) := by
  rintro ⟨P, hP, g, h, hid⟩
  let e1 : DualLeftMod (R := ℤ) zMod2Complex.X1.toModuleCat := {
    toFun := fun f => (f 0).unop
    map_add' := fun _ _ => rfl
    map_smul' := fun r f => by
      change (r * f 0).unop = r • (f 0).unop
      simp
  }
  let x0 : (T ℤ).obj (op zMod2Complex) := Submodule.Quotient.mk e1
  have hx0_2 : (2 : ℤ) • x0 = 0 := by
    change Submodule.Quotient.mk ((2 : ℤ) • e1) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨e1, ?_⟩
    ext f
    change (2 • f 0).unop = 2 * (f 0).unop
    simp [two_smul, two_mul]
  have hgx0_2 : (2 : ℤ) • g.hom x0 = 0 := by
    rw [two_zsmul] at hx0_2 ⊢
    rw [← map_add, hx0_2, map_zero]
  have hgx0 : g.hom x0 = 0 := two_smul_eq_zero_of_projective hgx0_2
  have hx0 : x0 = 0 := by
    have := congrArg (fun φ : (T ℤ).obj (op zMod2Complex) ⟶ (T ℤ).obj (op zMod2Complex) =>
      φ.hom x0) hid
    simpa [ModuleCat.hom_comp, hgx0] using this
  have hx0' : e1 ∈ LinearMap.range (dualMap zMod2Complex.d) :=
    (Submodule.Quotient.mk_eq_zero _).mp hx0
  rcases hx0' with ⟨φ, hφ⟩
  let f1 : zMod2Complex.X1.toModuleCat := fun _ => (1 : ℤᵐᵒᵖ)
  let f0 : zMod2Complex.X0.toModuleCat := fun _ => (1 : ℤᵐᵒᵖ)
  have hval := LinearMap.congr_fun hφ f1
  have hd : zMod2Complex.d.hom f1 = f0 + f0 := by
    funext i
    change (2 : ℤ) • f1 i = f0 i + f0 i
    rw [two_smul]
  have hLHS : (dualMap zMod2Complex.d φ) f1 = 2 * φ f0 := by
    change φ (zMod2Complex.d.hom f1) = 2 * φ f0
    rw [hd, map_add, two_mul]
  have hRHS : e1 f1 = 1 := rfl
  rw [hLHS, hRHS] at hval
  omega

/-- Equality of morphisms in `StableModCat R` implies their difference factors through a projective. -/
theorem factorsThroughProjective_of_quotient_eq {R : Type} [Ring R]
    {X Y : ModuleCat.{0} R} {f g : X ⟶ Y}
    (h : (stableQuotient R).map f = (stableQuotient R).map g) :
    FactorsThroughProjective (f - g) :=
  (CategoryTheory.Quotient.functor_map_eq_iff (stableHomRel R) f g).mp h

/-- Part 2: `RT` is neither the Auslander transpose of `ℤ / 2ℤ` nor an absolute left Kan extension. -/
theorem part2 :
    ∃ (R : Type) (_ : Ring R) (M : FPMod R),
      ∀ (D : Type 1) [Category.{0} D]
        (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
        (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
        RT.IsLeftKanExtension α →
        (∀ (P : S_mo_509802.ProjectivePresentation M),
          ¬ Nonempty ((T R).obj (op P.complex) ≅ RT.obj (op (Q.obj (zeroToMod M))))) ∧
        ¬ (RT ⋙ stableQuotient R).IsLeftKanExtension (Functor.whiskerRight α (stableQuotient R)) := by
  refine ⟨ℤ, inferInstance, h0FP zMod2Complex, ?_⟩
  intro D _ Q _ RT α hRT
  have hsub : ∀ d : Dᵒᵖ, Subsingleton (RT.obj d) := (part1 ℤ D Q).2 RT α hRT
  constructor
  · intro P ⟨e⟩
    have hPsub : Subsingleton ((T ℤ).obj (op P.complex)) := by
      refine ⟨fun a b => ?_⟩
      have := (hsub (op (Q.obj (zeroToMod (h0FP zMod2Complex))))).elim (e.hom.hom a) (e.hom.hom b)
      have h1 := congrArg (fun y => e.inv.hom y) this
      have ha : e.inv.hom (e.hom.hom a) = a := congrArg (fun φ => φ.hom a) e.hom_inv_id
      have hb : e.inv.hom (e.hom.hom b) = b := congrArg (fun φ => φ.hom b) e.hom_inv_id
      exact ha.symm.trans (h1.trans hb)
    have hid0 : 𝟙 ((T ℤ).obj (op P.complex)) = 0 := by
      apply ModuleCat.hom_ext
      ext x
      exact hPsub.elim _ _
    have iso1 := stablePresIso (R := ℤ) P
    have iso2 := stablePresIso (R := ℤ) zMod2Pres
    let isoP2 : (stableQuotient ℤ).obj ((T ℤ).obj (op zMod2Complex)) ≅
        (stableQuotient ℤ).obj ((T ℤ).obj (op P.complex)) :=
      iso2 ≪≫ iso1.symm
    have h0eq : (stableQuotient ℤ).map (𝟙 ((T ℤ).obj (op zMod2Complex))) =
        (stableQuotient ℤ).map (0 : (T ℤ).obj (op zMod2Complex) ⟶ _) := by
      have hidP : 𝟙 ((stableQuotient ℤ).obj ((T ℤ).obj (op P.complex))) =
          (stableQuotient ℤ).map (0 : (T ℤ).obj (op P.complex) ⟶ _) := by
        rw [← (stableQuotient ℤ).map_id, hid0]
      have hmap0 : 𝟙 ((stableQuotient ℤ).obj ((T ℤ).obj (op zMod2Complex))) =
          isoP2.hom ≫ (stableQuotient ℤ).map (0 : (T ℤ).obj (op P.complex) ⟶ _) ≫ isoP2.inv := by
        rw [← hidP, Category.id_comp, isoP2.hom_inv_id]
      rw [(stableQuotient ℤ).map_id, hmap0]
      let h₀ := (stableQuotient ℤ).preimage isoP2.hom
      let i₀ := (stableQuotient ℤ).preimage isoP2.inv
      rw [← (stableQuotient ℤ).map_preimage isoP2.hom, ← (stableQuotient ℤ).map_preimage isoP2.inv,
        ← (stableQuotient ℤ).map_comp, ← (stableQuotient ℤ).map_comp,
        Limits.zero_comp, Limits.comp_zero]
    have hfact : FactorsThroughProjective (𝟙 ((T ℤ).obj (op zMod2Complex)) - 0) :=
      factorsThroughProjective_of_quotient_eq h0eq
    rw [sub_zero] at hfact
    exact not_factorsThroughProj_zMod2 hfact
  · intro hKan
    obtain ⟨RTs, αs, _, hRTs, hval⟩ := part3 ℤ D Q
    let d := op (Q.obj (zeroToMod (h0FP zMod2Complex)))
    obtain ⟨iso⟩ := hval (h0FP zMod2Complex) zMod2Pres
    let u : (RT ⋙ stableQuotient ℤ) ⟶ RTs :=
      Functor.descOfIsLeftKanExtension (RT ⋙ stableQuotient ℤ)
        (Functor.whiskerRight α (stableQuotient ℤ)) RTs αs
    let v : RTs ⟶ (RT ⋙ stableQuotient ℤ) :=
      Functor.descOfIsLeftKanExtension RTs αs (RT ⋙ stableQuotient ℤ)
        (Functor.whiskerRight α (stableQuotient ℤ))
    have hvu : v ≫ u = 𝟙 RTs := by
      apply Functor.hom_ext_of_isLeftKanExtension RTs αs (G := RTs)
      calc αs ≫ Q.op.whiskerLeft (v ≫ u)
          = (αs ≫ Q.op.whiskerLeft v) ≫ Q.op.whiskerLeft u := by
              rw [Q.op.whiskerLeft_comp, Category.assoc]
        _ = Functor.whiskerRight α (stableQuotient ℤ) ≫ Q.op.whiskerLeft u := by
              rw [Functor.descOfIsLeftKanExtension_fac RTs αs (RT ⋙ stableQuotient ℤ)
                (Functor.whiskerRight α (stableQuotient ℤ))]
        _ = αs :=
              Functor.descOfIsLeftKanExtension_fac (RT ⋙ stableQuotient ℤ)
                (Functor.whiskerRight α (stableQuotient ℤ)) RTs αs
        _ = αs ≫ Q.op.whiskerLeft (𝟙 RTs) := by simp
    have hvu_d : v.app d ≫ u.app d = 𝟙 (RTs.obj d) :=
      congrArg (fun η : RTs ⟶ RTs => η.app d) hvu
    have hfact_id : (stableQuotient ℤ).map (𝟙 ((T ℤ).obj (op zMod2Complex))) =
        (stableQuotient ℤ).map (0 : (T ℤ).obj (op zMod2Complex) ⟶ _) := by
      let iso' : RTs.obj d ≅ (stableQuotient ℤ).obj ((T ℤ).obj (op zMod2Complex)) := iso
      have hidZ : 𝟙 ((stableQuotient ℤ).obj ((T ℤ).obj (op zMod2Complex))) =
          (iso'.inv ≫ v.app d) ≫ (u.app d ≫ iso'.hom) := by
        rw [Category.assoc, ← Category.assoc (v.app d), hvu_d, Category.id_comp, iso'.inv_hom_id]
      let a₀ := (stableQuotient ℤ).preimage (iso'.inv ≫ v.app d)
      let b₀ := (stableQuotient ℤ).preimage (u.app d ≫ iso'.hom)
      have ha₀ : a₀ = 0 := by
        apply ModuleCat.hom_ext
        ext x
        exact (hsub d).elim _ _
      have ha₀_map : (stableQuotient ℤ).map ((stableQuotient ℤ).preimage (iso'.inv ≫ v.app d)) =
          (stableQuotient ℤ).map (0 : (T ℤ).obj (op zMod2Complex) ⟶ RT.obj d) :=
        congrArg (stableQuotient ℤ).map ha₀
      rw [(stableQuotient ℤ).map_id, hidZ,
        ← (stableQuotient ℤ).map_preimage (iso'.inv ≫ v.app d),
        ← (stableQuotient ℤ).map_preimage (u.app d ≫ iso'.hom),
        ha₀_map, ← (stableQuotient ℤ).map_comp, Limits.zero_comp]
    have hfact : FactorsThroughProjective (𝟙 ((T ℤ).obj (op zMod2Complex)) - 0) :=
      factorsThroughProjective_of_quotient_eq hfact_id
    rw [sub_zero] at hfact
    exact not_factorsThroughProj_zMod2 hfact

end Part2

end OMA.Proof_mo_509802

/-- Root-level OMA solution theorem proving `OMA.S_mo_509802.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_509802.main :=
  ⟨OMA.Proof_mo_509802.part1, OMA.Proof_mo_509802.part2, OMA.Proof_mo_509802.part3⟩
